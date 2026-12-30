"use strict";
const assert=require("node:assert/strict");
const mod=(x,m)=>(x%m+m)%m;
const signPatterns=(d)=>1<<d;
function analyze(d,bits){
 const S=d+1,L=d+2,W=2*d,Q=W*S;
 const f=x=>{let j=mod(x,W);return (((bits>>(j%d))&1)^(j>=d?1:0))!==0};
 // F is residual short, f = residual forward sign.
 const F=x=>f(x)?x+d:x-d;
 function lab4(x){return mod(x,S) /* no, transport jumps S-F sign 1 or 2d+1; use exact below */;}
 const T=x=>F(x)-S,Tp=x=>F(x+S);
 const labelizer=(next,previous,maxgap,per)=>{
  const labels=new Int16Array(per+maxgap+10),lo=-maxgap;
  let reps=[];
  for(let i=lo;i<0;i++)if(next(i)>=0){reps.push(i);labels[i-lo]=reps.length;}
  const lab=i=>{let pts=[];while(!labels[i-lo]){pts.push(i);i=i>=0?previous(i):next(i);}let j=labels[i-lo];for(const q of pts)labels[q-lo]=j;return j-1;};
  const shift=reps.map(x=>lab(x+per));
  const extended=x=>{let p=Math.floor(x/per),t=lab(mod(x,per));if(p<0){for(;p<0;p++)t=shift.indexOf(t);}else while(p--)t=shift[t];return t;};
  return {lab:extended,reps,shift};
 };
 const k=labelizer(Tp,T,2*S,Q);
 assert(k.reps.length===S);
 const adj=new Int32Array(S);
 for(let x=0;x<Q;x++){
  let u=k.lab(x),v=k.lab(F(x));assert(u!==v);adj[u]|=1<<v;adj[v]|=1<<u;
 }
 // Need fourth set invariant under shift Q, known transport period bound.
 assert(k.shift.every((j,i)=>i===j));
 let valid=0,nonexcluded=0,nonFull=0,ex=[];
 for(let A=1;A<(1<<S);A++){
  let a=A,pc=0,ok=true;
  while(a){let b=a&-a,j=31-Math.clz32(b);if(adj[j]&A){ok=false;break;}a^=b;pc++;}
  if(!ok||pc%2===0)continue;
  valid++;
  let live=x=>((A>>k.lab(x))&1)!==0;
  let N=x=>live(x)?F(x):x+S,R=x=>live(x-S)?F(x):x-S;
  let U=x=>N(x)-L,Up=x=>R(x+L);
  let p=labelizer(Up,U,2*L,Q),q=labelizer(x=>N(N(x)),x=>R(R(x)),2*S,Q);
  let K=p.reps.length,M=q.reps.length;
  assert(K===pc+1&&M===2*(S-pc));
  const partner=q.reps.map(x=>q.lab(N(x)));
  const incidence=new Uint8Array(K*M);
  for(let x=0;x<Q;x++){
   let a=p.lab(x),b=q.lab(x);while(!incidence[a*M+b]){incidence[a*M+b]=1;a=p.shift[a];b=q.shift[b];}
  }
  if(incidence.some(x=>x===0))nonFull++;
  let survivors=[];
  for(let i=0;i<K;i++){
   let impossible=false;
   for(let j=0;j<M;j++)if(incidence[i*M+j]&&incidence[i*M+partner[j]]){impossible=true;break;}
   if(!impossible)survivors.push(i);
  }
  if(survivors.length){nonexcluded++;ex.push({A,pc,K,M,survivors});}
 }
 let alternating=true,evenRuns=0,run=1;
 for(let x=0;x<W;x++){if(f(x)===f(x+1))alternating=false;if(f(x)&&!f(x-1)){let n=1;while(n<W&&f(x+n))n++;if(n%2===0)evenRuns++;}}
 return {d,bits,valid,nonexcluded,nonFull,alternating,evenRuns,ex};
}
for(let d of process.argv.slice(2).map(Number)){
 let count={d,patterns:0,fourth:0,notExcluded:0,badWords:0,badNonAlternate:0,badEven:0,nonFull:0,nonFullNonAlternate:0},bad=[];
 for(let b=0;b<signPatterns(d);b++){let r=analyze(d,b);count.patterns++;count.fourth+=r.valid;count.notExcluded+=r.nonexcluded;count.nonFull+=r.nonFull;if(!r.alternating)count.nonFullNonAlternate+=r.nonFull;if(r.nonexcluded){count.badWords++;if(!r.alternating){count.badNonAlternate++;if(bad.length<20)bad.push(r);}if(r.evenRuns)count.badEven++;}}
 console.log(JSON.stringify({count,bad}));
}
