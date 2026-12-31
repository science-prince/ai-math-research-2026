// Reproduce with Node >=18: node audit.mjs
"use strict";
const ck=(b,m)=>{if(!b)throw Error(m);};
const rng=n=>[...Array(n).keys()];
let seed=744913841;
const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32;};
const shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=Math.floor(rand()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;};
const label=(m,g,i)=>g*(m+2)+i;
const bag=(m,a)=>Math.floor(a/(m+2));
const edge=(m,a,b)=>Math.min(a,b)*(3*(m+2))+Math.max(a,b);
const propBound=n=>Math.max(0,Math.ceil(n*(n-3)/6));
function empty(n){return Array.from({length:n},()=>Array(n).fill(-1));}
function nearEven(m,bye){
 const d=Array(m).fill(0);for(const u of bye)d[u]++;
 ck(d.every(n=>n%2===0),"even deficits");
 const donor=d.indexOf(Math.max(...d)),colors=rng(m).filter(c=>c!==donor),A=empty(m);
 const put=(i,j,c)=>{A[i][j]=A[j][i]=c;};
 for(let r=0;r<m-1;r++){
  put(m-1,r,colors[r]);
  for(let s=1;s<=m/2-1;s++)put((r+s)%(m-1),(r-s+(m-1))%(m-1),colors[r]);
 }
 const miss=()=>A.map(row=>{const S=new Set(row);ck(S.size===m,"proper complete edge coloring");return rng(m).find(j=>!S.has(j));});
 for(const c of colors)for(let z=0;z<d[c];z+=2){
  const u=miss(), all=new Set();let want;
  for(let a=0;a<m;a++)if(u[a]===donor&&!all.has(a)){
   const S=[a];all.add(a);
   for(let j=0;j<S.length;j++)for(let b=0;b<m;b++)
    if((A[S[j]][b]===donor||A[S[j]][b]===c)&&!all.has(b)){all.add(b);S.push(b);}
   if(S.filter(j=>u[j]===donor).length===2){want=S;break;}
  }
  ck(want,"needed alternating path");
  for(let i=0;i<want.length;i++)for(let j=i+1;j<want.length;j++){
   const u=want[i],v=want[j],z=A[u][v];if(z===donor||z===c)put(u,v,z===donor?c:donor);
  }
 }
 const M=miss(), old=rng(m).map(c=>rng(m).filter(i=>M[i]===c));
 const perm=bye.map(c=>old[c].shift());ck(perm.every(Number.isInteger),"desired multiset counts");
 return perm.map(i=>perm.map(j=>A[i][j]));
}
function plain(m){
 const A=empty(m);
 if(m%2){for(let x=0;x<m;x++)for(let y=x+1;y<m;y++)A[x][y]=A[y][x]=(x+y)%m;}
 else if(m){
  for(let r=0;r<m-1;r++){
   A[m-1][r]=A[r][m-1]=r;
   for(let s=1;s<=m/2-1;s++){const a=(r+s)%(m-1),b=(r-s+m-1)%(m-1);A[a][b]=A[b][a]=r;}
  }
 }
 return A;
}
function sourcePlan(m,k,next,bye){
 let M;
 if(bye&&m%2===0){M=nearEven(m,bye);}
 else {
  M=plain(k);
  if(bye){
   const P=Array(m);
   for(let i=0;i<m;i++)P[(2*i)%m]=bye[i];
   ck(new Set(P).size===m,"odd bye bijection");
   M=M.map(row=>row.map(c=>c<0?c:P[c]));
  }
 }
 for(let x=0;x<k;x++){
  const row=M[x].filter(d=>d>=0);ck(row.length===k-1&&new Set(row).size===k-1&&row.every(c=>c<next),"edge witness capacity");
  if(bye)ck(!row.includes(bye[x]),"required unused witness");
 }
 return M;
}
function fromMaps(m, sizes, maps){
 const r=[];
 for(let g=0;g<3;g++){
  const h=(g+1)%3,k=sizes[g],N=sourcePlan(m,k,sizes[h],maps?.[g]);
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)r.push([label(m,g,i),label(m,g,j),label(m,h,N[i][j])]);
 }
 return r;
}
function aligned(m,H,L){
 const maps=Array.from({length:3},()=>Array(m));
 for(let g=0;g<3;g++)for(let j=0;j<H[g].length;j++){
  maps[g][H[g][j]]=H[(g+1)%3][j];
  if(L)maps[g][L[g][j]]=H[(g+1)%3][j];
 }
 return maps;
}
function balanced(m,r){
 const sizes=[m+(r>=1),m+(r>=2),m];if(!m)return {sizes,r:[]};
 if(m%2||r===0&&m===0)return {sizes,r:fromMaps(m,sizes)};
 const k=m/2,H=Array.from({length:3},()=>rng(k)),L=Array.from({length:3},()=>rng(k).map(x=>x+k));
 const X=fromMaps(m,[m,m,m],aligned(m,H,L));
 for(let j=0;j<k;j++){
  if(r>=1)X.push([label(m,0,m),label(m,0,j+k),label(m,1,j)],[label(m,0,m),label(m,0,j),label(m,2,j+k)]);
  if(r>=2)X.push([label(m,1,m),label(m,1,j),label(m,0,j)],[label(m,1,m),label(m,1,j+k),label(m,2,j)]);
 }
 return {sizes,r:X};
}
function audit(m,sizes,R,flips,type,full=false,perfect=false,inside=true){
 const V=sizes.flatMap((n,g)=>rng(n).map(i=>label(m,g,i))),U=new Set(V),seen=new Set();
 const out=(a,b)=>{
  const u=bag(m,a),v=bag(m,b),e=edge(m,a,b);
  if(u===v){const s=(Math.imul(e,92310453)^Math.imul(seed,21))>>>0;return (a<b)===(((s^(s>>>15))&1)!==0);}
  const p=type==="cyclic"?(v-u+3)%3===1:v>u;
  return p!==flips.has(e);
 };
 let allCross=0;
 for(const w of R){
  ck(new Set(w).size===3&&w.every(v=>U.has(v)),"valid triple");
  ck(w.filter(a=>w.filter(b=>b!==a&&out(a,b)).length===2).length===1,"directed TT3");
  const G=new Set(w.map(a=>bag(m,a)));if(G.size===3)allCross++;
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
   const e=edge(m,w[i],w[j]);ck(!seen.has(e),"edge disjoint");seen.add(e);
  }
 }
 if(inside)for(let g=0;g<3;g++)for(let i=0;i<sizes[g];i++)for(let j=i+1;j<sizes[g];j++)ck(seen.has(edge(m,label(m,g,i),label(m,g,j))),"covers all internal arcs");
 if(full||perfect){
  const deg=new Map(V.map(v=>[v,0]));
  for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++)if(!seen.has(edge(m,V[i],V[j]))){
   deg.set(V[i],deg.get(V[i])+1);deg.set(V[j],deg.get(V[j])+1);
  }
  ck([...deg.values()].every(x=>x===(perfect?1:0)),"exact form of leave");
 }
 return {allCross,arcs:seen.size};
}
function exactPerturb(m,q){
 const h=m%2?m:m/2, all=Array.from({length:3},()=>shuffle(rng(m))),H=all.map(a=>a.slice(0,h)),L=m%2?null:all.map(a=>a.slice(h));
 const S=new Set(),V=new Set(),T=[];
 for(let j=0;j<q;j++){
  const g=Math.floor(rand()*3),a=label(m,g,H[g][j]),b=label(m,(g+1)%3,H[(g+1)%3][j]);
  ck(!V.has(a)&&!V.has(b),"matching as a global constraint");V.add(a);V.add(b);S.add(edge(m,a,b));
  T.push(H.map((A,g)=>label(m,g,A[j])));
 }
 const Q=fromMaps(m,[m,m,m],aligned(m,H,L));
 for(const z of Q)for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)ck(!S.has(edge(m,z[i],z[j])),"all flips unused");
 const v=audit(m,[m,m,m],[...Q,...T],S,"cyclic",m%2===1&&q===m,m%2===0&&q===h);
 ck(v.allCross===q&&v.arcs===3*(propBound(3*m)+q),"exact perturbation certificate");
 return v.arcs;
}
function generalPerturb(m){
 const F=new Set(),maps=[];
 for(let g=0;g<3;g++){
  const P=m%2?shuffle(rng(m)):shuffle(rng(m)).map(i=>i>>1).map((_,i,a)=>i%2===0?Math.floor(rand()*m):a[i]);
  if(m%2===0)for(let i=1;i<m;i+=2)P[i]=P[i-1];
  const R=Array(m).fill(-1), counts=Array(m).fill(0),spare=[];
  for(let i=0;i<m;i++){
   if(rand()<.65){R[i]=P[i];counts[R[i]]++;F.add(edge(m,label(m,g,i),label(m,(g+1)%3,R[i])));}
   else spare.push(i);
  }
  if(m%2){
   ck(counts.every(x=>x<=1),"partial matching");
   const cand=rng(m).filter(i=>!counts[i]);for(const j of spare)R[j]=cand.pop();
  }else{
   const odd=rng(m).filter(i=>counts[i]%2);
   ck(odd.length<=spare.length,"odd receiver capacity");
   for(const j of odd)R[spare.pop()]=j;
   ck(spare.length%2===0,"spare paired");
   for(const i of spare)R[i]=0;
  }
  maps.push(R);
 }
 const Q=fromMaps(m,[m,m,m],maps);
 for(const z of Q)for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)ck(!F.has(edge(m,z[i],z[j])),"robust unused flips");
 const r=audit(m,[m,m,m],Q,F,"cyclic");ck(r.arcs===3*propBound(3*m),"robust bound");
 return {flips:F.size,arcs:r.arcs};
}
function trans(m,r){
 const sizes=[m+(r>=1),m+(r>=2),m];
 if(r===0){
  const h=m%2?m:m/2,H=Array.from({length:3},()=>rng(h)),L=m%2?null:Array.from({length:3},()=>rng(h).map(x=>x+h));
  const Q=fromMaps(m,sizes,aligned(m,H,L));
  for(let j=0;j<h;j++)Q.push(H.map((A,g)=>label(m,g,A[j])));
  return audit(m,sizes,Q,new Set(),"transitive",!!(m%2),!(m%2),true).arcs;
 }
 if(r===1){
  const {r:Q}=balanced(m,1);
  for(let j=0;j<m/2;j++)Q.push([label(m,0,j),label(m,1,j),label(m,2,j)],[label(m,0,m),label(m,1,j+m/2),label(m,2,j)]);
  return audit(m,sizes,Q,new Set(),"transitive",true,false,true).arcs;
 }
 const s=m+1,H=Array.from({length:3},()=>rng(s)),Q=fromMaps(s,[s,s,s],aligned(s,H,null));
 for(let j=0;j<s;j++)Q.push(H.map((A,g)=>label(s,g,A[j])));
 return audit(s,sizes,Q.filter(w=>!w.includes(label(s,2,m))),new Set(),"transitive",false,true,false).arcs;
}
let cases=0,baseArcs=0,transCases=0,transArcs=0,robustCases=0,robustReversals=0,robustArcs=0,exactCases=0,exactArcs=0;
for(const m of [...rng(45),64,96,128]){
 for(let r=0;r<3;r++){
  const b=balanced(m,r),a=audit(m,b.sizes,b.r,new Set(),"cyclic");
  ck(b.r.length===propBound(3*m+r)&&a.allCross===0,"balanced exact integer formula");
  cases++;baseArcs+=a.arcs;
 }
 if(m){transCases++;transArcs+=trans(m,0);}
 if(m&&m%2===0){transCases+=2;transArcs+=trans(m,1)+trans(m,2);}
 if(m&&m<=44){
  for(let k=0;k<7;k++){
   const v=generalPerturb(m);robustCases++;robustReversals+=v.flips;robustArcs+=v.arcs;
  }
  const h=m%2?m:m/2;
  for(const q of rng(h+1)){exactCases++;exactArcs+=exactPerturb(m,q);}
 }
}
console.log(JSON.stringify({cases,baseArcs,transCases,transArcs,robustCases,robustReversals,robustArcs,exactCases,exactArcs}));
