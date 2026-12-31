// Reproduce with Node >=18: node audit.mjs
"use strict";
const ck=(b,m)=>{if(!b) throw Error(m);};
const rng=n=>[...Array(n).keys()];
let seed=8142375;
const ran=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32;};
const shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=Math.floor(ran()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;};
function edges(d){const a=[];for(let x=0;x<1<<d;x++)for(let i=0;i<d;i++)if(!(x>>i&1))a.push([x,i]);return a;}
const bits=x=>{let c=0;while(x){c++;x&=x-1;}return c;};
const get=(M,x,i)=>M[x]>>i&1;
function put(M,x,i,b){
 const y=x^(1<<i),s=1<<i;
 if(b){M[x]|=s;M[y]|=s;}else {M[x]&=~s;M[y]&=~s;}
}
function witnesses(M,x,i,d){
 const y=x^(1<<i),A=[];
 for(let j=0;j<d;j++)if(j!==i&&get(M,x,j)&&get(M,y,j)&&get(M,x^(1<<j),i))A.push(j);
 return A;
}
function isSpanner(M,d,E=edges(d)){return E.every(([x,i])=>get(M,x,i)||witnesses(M,x,i,d).length);}
function generate(d,saturated){
 const M=new Uint32Array(1<<d),E=edges(d);
 if(saturated){for(const [x,i] of shuffle([...E]))if(!witnesses(M,x,i,d).length)put(M,x,i,1);}
 else {
  M.fill((1<<d)-1);
  for(const [x,i] of shuffle([...E])){
   put(M,x,i,0);
   if(!isSpanner(M,d,E))put(M,x,i,1);
  }
 }
 return M;
}
function product(r,s){
 const d=r+s,N=1<<d,M=new Uint32Array(N),R=(1<<r)-1;
 function syndrome(x){let u=0,i=1;while(x){if(x&1)u^=i;x>>=1;i++;}return u;}
 const H=rng(N).map(x=>syndrome(x&R)===0||syndrome(x>>r)===0);
 for(const [x,i] of edges(d))if(H[x]||H[x^(1<<i)])put(M,x,i,1);
 return M;
}
function fullSquares(M,d){
 const S=[];for(let x=0;x<M.length;x++)for(let i=0;i<d;i++)if(!(x>>i&1))for(let j=i+1;j<d;j++)if(!(x>>j&1)
   &&get(M,x,i)&&get(M,x,j)&&get(M,x^(1<<i),j)&&get(M,x^(1<<j),i))S.push([x,i,j]);
 return S;
}
let missingWitnesses=0,goodEndpoints=0,chargedPairs=0,chargedSquares=0,maxWitness=0;
function intervals(M,d,t){
 const N=M.length,E=edges(d),deg=Array.from(M,bits),S=E.filter(([x,i])=>get(M,x,i)).length;
 ck(S*2===deg.reduce((a,b)=>a+b,0),"incident degree sum");
 const high=deg.map(x=>x>t),h=deg.map((_,x)=>rng(d).filter(i=>get(M,x,i)&&high[x^(1<<i)]).length);
 const k=deg.map((z,x)=>z-h[x]),Hs=rng(N).filter(x=>high[x]);
 const K=Hs.reduce((z,x)=>z+k[x],0),H=Hs.reduce((z,x)=>z+h[x],0),U=Hs.reduce((z,x)=>z+k[x]*h[x],0);
 const Sh=Hs.reduce((z,x)=>z+h[x]**2,0),Sk=Hs.reduce((z,x)=>z+k[x]**2,0);
 let B=0,G=0,lowInterior=0;
 const bad=Array(N).fill(0),unique=new Map(),used=new Set(),middle=new Map();
 const pair=(i,j)=>Math.min(i,j)*d+Math.max(i,j);
 const pkey=(x,i)=>Math.min(x,x^(1<<i))*d+i;
 for(const [x,i] of E){
  const y=x^(1<<i);let yes=false;
  if(!get(M,x,i)){
   const J=witnesses(M,x,i,d);ck(J.length>0,"all missing edges spanned");missingWitnesses+=J.length;
   for(const j of J){
    const u=x^(1<<j),v=y^(1<<j);
    for(const q of [u,v])if(!high[q]){
     const code=q*d*d+pair(i,j); const e=pkey(x,i);
     ck(!unique.has(code)||unique.get(code)===e,"each low internal pair determines at most one missing side");
     unique.set(code,e);
    }
   }
   const l=J.find(j=>high[x^(1<<j)]&&high[y^(1<<j)]);
   if(!high[x]&&!high[y]&&l!==undefined){
    yes=true;G++;
    const u=x^(1<<l),v=y^(1<<l),cc=pkey(u,i);
    if(!middle.has(cc))middle.set(cc,new Set());
    middle.get(cc).add(l);
    for(const [a,j] of [[x,u],[y,v]]){
     const z=(a*N+j)*d+i;ck(!used.has(z),"injective endpoint incidence");used.add(z);goodEndpoints++;
    }
   }else if(!high[x]&&!high[y])lowInterior++;
  }
  if(!yes){B++;bad[x]++;bad[y]++;}
 }
 ck(2*G===d*N-2*B&&U>=2*G&&used.size===2*G,"weighted exposure");
 for(const J of middle.values()){maxWitness=Math.max(maxWitness,J.size);ck(J.size<=d-1,"middle direction capacity");}
 const lowPairs=rng(N).filter(x=>!high[x]).reduce((z,x)=>z+deg[x]*(deg[x]-1)/2,0);
 ck(lowInterior<=unique.size&&unique.size<=lowPairs&&B<=S+Hs.length*d+lowPairs,"low internal bound");
 for(let e=1;e<d;e++){
  const typical=rng(N).filter(x=>bad[x]<=e),singleton=typical.filter(x=>h[x]===1);
  for(const x of singleton){const y=rng(d).map(i=>x^(1<<i)).find((u,i)=>get(M,x,i)&&high[u]);ck(h[y]>=d-e&&k[y]<=e,"single high anchor capacity");}
  ck(singleton.length*(d-e)<=H*e,"aggregate singleton count");
  ck(typical.every(x=>!high[x]&&h[x]>=1),"typical classification");
 }
 const S4=fullSquares(M,d);
 const count=new Map(),sqCount=new Map();
 let pairCount=0;
 for(const c of Hs){
  const J=rng(d).filter(i=>get(M,c,i)&&high[c^(1<<i)]);
  for(let i=0;i<J.length;i++)for(let j=i+1;j<J.length;j++){
   pairCount++;
   const a=J[i],b=J[j],u=c^(1<<a),v=c^(1<<b);
   if(get(M,u,b)&&get(M,v,a)){
    const z=(c&~((1<<a)|(1<<b)))*d*d+pair(a,b);
    sqCount.set(z,(sqCount.get(z)??0)+1);
   }else{
    const z=!get(M,u,b)?u*d+b:v*d+a;
    count.set(z,(count.get(z)??0)+1);
   }
  }
 }
 for(const [z,v] of count){ck(v<=h[Math.floor(z/d)],"single missing-incidence charge cap");chargedPairs+=v;}
 for(const [,v] of sqCount){ck(v<=4,"at most four centers per square");chargedSquares+=v;}
 ck(pairCount===(Sh-H)/2&&pairCount<=d*H-U-Sh+4*S4.length,"square charging");
 ck(K+H/2<=S&&U*(H+K)<=d*K*H,"harmonic bound");
 ck(U*U<=Sh*Sk&&Sk<=d*K-U,"second moment");
 return {S,squares:S4.length};
}
let fullStates=0,finiteSpanners=0,finiteSaturated=0,randomSpanners=0,randomSaturated=0,products=0,sweeps=0;
const minima=[];
for(const d of [2,3]){
 const E=edges(d),M=new Uint32Array(1<<d);let a=Infinity,b=Infinity;
 for(let s=0;s<1<<E.length;s++){
  fullStates++;
  M.fill(0);for(let j=0;j<E.length;j++)if(s>>j&1)put(M,E[j][0],E[j][1],1);
  if(!isSpanner(M,d,E))continue;
  const c=bits(s);a=Math.min(a,c);finiteSpanners++;
  if(!fullSquares(M,d).length){b=Math.min(b,c);finiteSaturated++;}
  for(let t=0;t<=d;t++){intervals(M,d,t);sweeps++;}
 }
 minima.push([d,a,b]);
}
for(let d=3;d<=8;d++)for(let j=0;j<12;j++){
 const sat=j%2===0,M=generate(d,sat);
 for(let t=0;t<=d;t++){const z=intervals(M,d,t);if(sat)ck(z.squares===0,"generated legally C4-free");sweeps++;}
 if(sat)randomSaturated++;else randomSpanners++;
}
const scores=[];
for(const [r,s] of [[1,1],[1,3],[3,3],[3,7],[7,7]]){
 const M=product(r,s),d=r+s;
 const a=1/(r+1),b=1/(s+1),claim=M.length*(r*a*(1-b)+r*b/2+s*b*(1-a)+s*a/2);
 const z=intervals(M,d,Math.floor(d/3));sweeps++;products++;
 ck(z.S===claim,"exact perfect-cover product count");scores.push({d,...z});
}
console.log(JSON.stringify({minima,fullStates,finiteSpanners,finiteSaturated,randomSpanners,randomSaturated,products,scores,sweeps,missingWitnesses,goodEndpoints,chargedPairs,chargedSquares,maxWitness}));
