"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto");
const mod=(x,n)=>((x%n)+n)%n;
function raw(k,depth,limit){
 const m=4*k,t=2*m-1,q=t+depth-1,R=q+1,b=x=>x===0?2:x===2?0:x;
 const used=Array.from({length:R},(_,i)=>1n<<BigInt(b(i)));
 const C=Array.from({length:R},(_,i)=>[b(i)]),seen=new Map();
 for(let x=1;x<limit;x++){
  if(x>R+2){
   let key=used.map(w=>w.toString(16)).join(",");
   if(seen.has(key)){let J=seen.get(key),Q=x-J;return {m,t,q,R,J,Q,C};}
   seen.set(key,x);
  }
  let floor=Math.max(0,x-R),row=1n<<BigInt(b(x)-floor);C[0].push(b(x));
  for(let i=1;i<R;i++){
   let z=used[i]|row,v=(z+1n)&~z,y=floor+v.toString(2).length-1;
   used[i]|=v;row|=v;C[i].push(y);
  }
  if(x>=R)for(let i=0;i<R;i++)used[i]>>=1n;
 }
 throw Error("no literal state return");
}
function lift(next,prev,maxgap,per){
 const cyc=new Int32Array(per);cyc.fill(-1);const ht=new Int32Array(per),wind=[];
 for(let r=0;r<per;r++)if(cyc[r]<0){
  let id=wind.length,x=r,j=r;
  do{assert(cyc[j]<0);cyc[j]=id;ht[j]=Math.floor(x/per);let y=next(x);assert(y>x&&prev(y)===x);x=y;j=mod(x,per);}while(j!==r);
  assert((x-r)%per===0);wind.push((x-r)/per);
 }
 const offset=[];let total=0;for(let w of wind){offset.push(total);total+=w;}
 const identifier=x=>{let r=mod(x,per),i=cyc[r];return offset[i]+mod(Math.floor(x/per)-ht[r],wind[i]);};
 const map=new Int32Array(total);map.fill(-1);const reps=[];
 for(let x=-maxgap;x<0;x++)if(next(x)>=0){let id=identifier(x);assert(map[id]===-1);map[id]=reps.length;reps.push(x);}
 assert.equal(reps.length,total);
 const lab=x=>{let i=map[identifier(x)];assert(i>=0);return i;};
 return {lab,reps,wind};
}

function diag(label,m,r,P,dis,F=null){
 let L=m+r-1,T=L+1,md=x=>mod(x,P),A=[],O=new Set(),C=new Set(),Oplus=new Set(),Ozero=new Set(),Cminus=new Set(),Czero=new Set(),miss=new Map(),missIn=new Map(),lanes=new Set();
 let hash=crypto.createHash("sha256"),E=null,H=0,stepSum=0,hSum=0;
 for(let x=0;x<P;x++){
  let ds=dis(x),S=new Set(ds),B=ds.filter(g=>g>0).length,delta=B-r;
  assert.equal(ds.length,2*r);assert.equal(S.size,2*r);assert(delta>=-1&&delta<=1);
  let lo=new Set(Array.from({length:2*m-1},(_,j)=>j-m+1));
  for(let i=0;i<ds.length;i++){
   let d=ds[i],y=x+d;assert(Math.abs(d)>=m&&Math.abs(d)<=T);assert.equal(dis(y)[i],-d);
   if(Math.abs(d)===T)lanes.add(i);
   if(d>0)for(let v=-T;v<d;v++)if(!lo.has(v))assert(x+v+dis(x+v)[i]<x);
   lo.add(d);
  }
  if(S.has(T)){assert(!S.has(-T));O.add(x);if(delta===1)Oplus.add(x);else{assert.equal(delta,0);Ozero.add(x);}}
  if(S.has(-T)){assert(!S.has(T));C.add(x);if(delta===-1)Cminus.add(x);else{assert.equal(delta,0);Czero.add(x);}}
  if(delta===1)assert(S.has(T));if(delta===-1)assert(S.has(-T));
  for(let g=m;g<=L;g++){if(!S.has(g)){assert(!miss.has(x));miss.set(x,g);}if(!S.has(-g)){assert(!missIn.has(x));missIn.set(x,g);}}
  A[x]={ds,S,B,delta};
 }
 assert(lanes.size<=1);
 assert.equal(Oplus.size,Cminus.size);assert.equal(O.size,C.size);
 for(let x=0;x<P;x++){
  assert.equal(O.has(x),C.has(md(x+T)));
  assert.equal(miss.has(x),Ozero.has(x)||Cminus.has(x));
  assert.equal(missIn.has(x),Czero.has(x)||Oplus.has(x));
  if(miss.has(x)){let g=miss.get(x),y=md(x+g);assert.equal(missIn.get(y),g);assert.equal(Ozero.has(x),Czero.has(y));assert.equal(Cminus.has(x),Oplus.has(y));}
  if(missIn.has(x))assert.equal(miss.get(md(x-missIn.get(x))),missIn.get(x));
 }
 let intervals=0;
 for(let x=0;x<P;x++){
  let e=0,ep=0,pos=0,neg=0,spikes=0;
  for(let g=1;g<=T;g++){let b=x-g,bi=md(b),a=dis(b).filter(z=>z>=g).length,f=g<=m?r:Math.max(0,L+1-g),e0=a-f,expected=0;
   if(Oplus.has(bi))expected=1;
   if(Cminus.has(bi)&&g<=miss.get(bi))expected=-1;
   if(Ozero.has(bi)&&g>miss.get(bi))expected=1;
   assert.equal(e0,expected);e+=Math.abs(e0);if(e0>0)pos++;if(e0<0)neg++;
  }
  // independent forward profile from future targets
  for(let g=0;g<T;g++){let f=g<m?r:Math.max(0,L-g),a=dis(x+g).filter(z=>z< -g).length;ep+=Math.abs(a-f);}
  if(E===null)E=e;else assert.equal(E,e);
  for(let b=x-m;b<x;b++)if(A[md(b)].delta!==0)spikes++;
  assert(spikes<=E);intervals+=pos+neg;
  if(F){
   let count=0;for(let u=x-3*T-1;u<x;u++)if(O.has(md(u))){let v=F(u+T);assert(v>u&&v-u<=T+L);if(u+T<x&&x<=v+T)count++;}
   assert.equal(count,E);assert.equal(ep,E);
  }
  hash.update(JSON.stringify([A[x].ds,miss.get(x)??0,pos,neg])+"\n");
 }
 if(F){
  for(let x of O){let y=x+T,u=F(y),g=Math.abs(u-y);assert(O.has(md(u)));assert(u>x);assert.equal(F(F(y)),y);stepSum+=u-x;if(u>y){H++;assert(Cminus.has(md(y))&&Oplus.has(md(u)));}else assert(Czero.has(md(y))&&Ozero.has(md(u)));}
  assert.equal(stepSum,E*P);assert.equal(H,Oplus.size);assert(H*(T+m)<=E*P);
 }
 if(Oplus.size===0){
  for(let x of O){let g=miss.get(x),u=x+g-T;assert(O.has(md(u)));hSum+=x-u;}
  assert.equal(hSum,E*P);assert(E*P<=r*O.size);
 }
 assert.equal(intervals,E*P);
 console.log(JSON.stringify({label,m,r,P,E,overflowLane:[...lanes],O:O.size,Oplus:Oplus.size,Cminus:Cminus.size,Ozero:Ozero.size,Czero:Czero.size,intervals,H,stepSum,hSum,digest:hash.digest("hex")}));
}
function sharp(k){let m=4*k,d=m+1,S=m+2,L=m+3,T=m+4,P=m*T/2;let dis=x=>{let r=mod(x,4),a=mod(x,2*T);return [mod(x,2*m)<m?m:-m,mod(x,2*m)<m?-m:m,mod(x,2)?-d:d,[S,S,-S,-S][r],[L,d,-d,-L][r],a<T?T:-T,(a<T?[-L,-L,-L,d]:[-d,L,L,L])[r],[-S,-S,S,S][r]]};diag("sharp-earlier-overflow-k"+k,m,4,P,dis);}
function r2(m){let S=m+1,T=m+2,P=2*S,dis=x=>[mod(x,2)?-m:m,mod(x,P)<S?S:-S,mod(x,P)<S?-S:S,mod(x,2)?T:-T];let F=x=>mod(x,2)?x+m:x-m;diag("constant-birth-r2-m"+m,m,2,P,dis,F);}
function synthetic(){let m=4,d=5,S=6,L=7,T=8,P=72;
 let word=[-7,-7,-7,7,-7,-7,-7,5,7,7,-7,7,-5,7,7,-7,-7,7,-7,7,-7,-7,7,7,-7,7,-7,7,7,-7,-7,5,-7,7,-7,-7,-5,7,7,7,-7,7,7,7,-7,-7,-7,7,-7,-7,-7,7,7,7,-7,7,7,7,-7,-7,-7,7,-7,-7,-7,7,7,7,-7,7,7,7],O=new Set([9,10,14,15,16,19,20,21,25,26,36,41,51,56,66,71]);
 let N=x=>mod(x,12)===0?x-d:x+L,R=x=>mod(x,12)===S+1?x+d:x-L,F=x=>x+word[mod(x,P)]===N(x)?R(x):N(x);
 let dis=x=>{let a=mod(x,8),r=mod(x,12);return [a<4?4:-4,a<4?-4:4,mod(x,2)?-5:5,r<2?6:r===6||r===7?-6:mod(x,2)?5:-5,r===0?7:r===7?-7:r===1?5:r===6?-5:r<6?6:-6,r<6?-6:6,word[mod(x,P)],O.has(mod(x,P))?8:O.has(mod(x-8,P))?-8:F(x)-x]};
 diag("abstract-last-overflow",m,4,P,dis,F);
}
function genuineFirst7Alternative(){
 let {m,t,q,J,Q,C}=raw(1,7,50000),L=m+3,T=L+1,gap=new Int16Array(Q);
 for(let j=0;j<Q;j++){let x=J+j,A=new Set(Array.from({length:2*L+1},(_,i)=>x-L+i));for(let a=0;a<=q;a++)assert(A.delete(C[a][x]));assert.equal(A.size,1);gap[j]=[...A][0]-x;}
 const F=x=>x+gap[mod(x-J,Q)],V=x=>F(x+T),Pr=x=>F(x)-T,W=lift(V,Pr,2*T-1,Q);
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 let w=1;for(let z of W.wind)w=w/gcd(w,z)*z;let P=w*Q,n=W.reps.length,cross=0;for(let x=-L;x<0;x++)if(F(x)>=0)cross++;
 assert.equal(cross%2,0);
 let pair=null;
 for(let a=0;a<n&&!pair;a++)for(let b=a+1;b<n&&!pair;b++){
  let O=x=>W.lab(x)===a||W.lab(x)===b,ok=true;
  for(let x=0;x<P;x++)if(O(x)&&O(x+T)){ok=false;break;}
  if(ok)pair=[a,b];
 }
 assert(pair!==null);const O=x=>pair.includes(W.lab(x));
 let dis=x=>Array.from({length:7},(_,i)=>{let z=J+mod(x-J,Q);return C[t+i][z]-z;}).concat(O(x)?T:O(x-T)?-T:F(x)-x);
 let cnt=Array(8).fill(0);for(let x=-T;x<0;x++)for(let i=0;i<8;i++)if(x+dis(x)[i]>=0)cnt[i]++;
 assert(cnt.every(c=>c%2===0));console.log(JSON.stringify({label:"genuine-lower-alternative-not-actual-last",J,Q,P,pair,cnt}));
 diag("genuine-first7-alternative-last",m,4,P,dis,F);
}
for(let k of [1,3,5,7,9,15,25])sharp(k);
for(let m of [1,5,9,13,25])r2(m);
synthetic();genuineFirst7Alternative();
