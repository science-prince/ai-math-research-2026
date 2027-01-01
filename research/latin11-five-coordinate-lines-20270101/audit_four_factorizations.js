#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const n=11,N=1<<n,full=N-1, R=Array.from({length:n},(_,i)=>i);
const pop=Uint8Array.from({length:N},(_,m)=>m.toString(2).replaceAll('0','').length);
const sum=Uint8Array.from({length:N},(_,m)=>R.reduce((s,i)=>s+((m>>i&1)?i:0),0)%11);
const pc=b=>31-Math.clz32(b);
function canon(S){
 let best=N;
 for(let a=1;a<n;a++)for(let b=0;b<n;b++){
  let T=0;
  for(let i=0;i<n;i++)if(S>>i&1)T|=1<<((a*i+b)%n);
  if(T<best)best=T;
 }
 return best;
}
function orbits(k) {
 let got=new Map();
 for(let m=0;m<N;m++)if(pop[m]===k){const f=canon(m);got.set(f,(got.get(f)||0)+1);}
 return [...got].sort((a,b)=>a[0]-b[0]).map(([m,sz])=>[R.filter(i=>m>>i&1),sz]);
}
function addCompletion(A) {
 const am=A.reduce((s,r)=>s|(1<<r),0), B=R.filter(i=>!(am>>i&1));
 const k=A.length, avail=R.map(r=>R.map(c=>1<<((r+c)%n)));
 const ix=new Int16Array(N).fill(-1), M=[];
 for(let m=0;m<N;m++)if(pop[m]===k){ix[m]=M.length;M.push(m);}
 const cnt=new Uint32Array(M.length**2), path=new Int32Array(M.length**2).fill(-1);
 let visits=0,tot=0;
 function scan(t,U,V,seq) {
   visits++;
   if(t===B.length){const id=ix[full^U]*M.length+ix[full^V];cnt[id]++;tot++;
     if(path[id]===-1)path[id]=seq;return;}
   const r=B[t];let rem=full^U;
   while(rem){const b=rem&-rem,c=pc(b),d=avail[r][c];rem^=b;
     if(!(V&d))scan(t+1,U|b,V|d,seq*11+c);}
 }
 scan(0,0,0,0);
 let compatible=0,miss=0,min=1e9,max=0;const target=A.reduce((a,b)=>a+b,0)%11;
 for(let i=0;i<M.length;i++)for(let j=0;j<M.length;j++){
  const e=cnt[i*M.length+j];
  if((sum[M[j]]-sum[M[i]]+11)%11===target){compatible++;if(!e)miss++;min=Math.min(min,e);}
  else assert.equal(e,0);
  max=Math.max(max,e);
 }
 // Decode and re-check every stored completion.
 for(let i=0;i<M.length;i++)for(let j=0;j<M.length;j++){
  let code=path[i*M.length+j];if(code<0)continue;
  let U=0,V=0;for(let t=B.length-1;t>=0;t--){
   const c=code%11,r=B[t],d=avail[r][c];code=Math.floor(code/11);
   assert.ok(!(U>>c&1)&&!(V&d));U|=1<<c;V|=d;
  }
  assert.equal(U,full^M[i]);assert.equal(V,full^M[j]);
 }
 return {B,M,ix,cnt,path,stats:{visits,tot,compatible,miss,min,max}};
}
function check(A, comp) {
 const k=A.length, G=Array.from({length:k},()=>new Uint8Array(n)), E=new Uint8Array(n).fill((1<<k)-1);
 let squares=0, orig=0, nodes=0, choices=0, lexical=0, nativeWitness=[], distances={}, closest=null;
 function find() {
  const chosen=new Int8Array(k).fill(-1);
  function go(t,U,V) {
    choices++;
    if(t===k){const id=comp.ix[U]*comp.M.length+comp.ix[V];return comp.cnt[id]?id:-1;}
    let C=full^U;
    while(C){const b=C&-C,c=pc(b),d=1<<G[t][c];C^=b;
      if(V&d)continue;chosen[t]=c;
      const a=go(t+1,U|b,V|d);if(a>=0)return a;}
    return -1;
  }
  const id=go(0,0,0);assert.ok(id>=0,JSON.stringify({A,G:G.map(x=>Array.from(x))}));
  const col=new Int8Array(n).fill(-1);
  A.forEach((r,t)=>col[r]=chosen[t]);
  let q=comp.path[id];
  for(let t=comp.B.length-1;t>=0;t--){col[comp.B[t]]=q%11;q=Math.floor(q/11);}
  let mC=0,mS=0;
  for(let r=0;r<n;r++){
   const c=col[r],t=A.indexOf(r), z=t<0?(r+c)%11:G[t][c];
   assert.ok(c>=0&&!(mC>>c&1)&&!(mS>>z&1));mC|=1<<c;mS|=1<<z;
  }
  assert.equal(mC,full);assert.equal(mS,full);
  return Array.from(col);
 }
 function row(t){
  nodes++;
  if(t===k-1){
   for(let j=0;j<n;j++){assert.equal(pop[E[j]],1);G[t][j]=(A[pc(E[j])]+j)%11;}
   squares++;let d=0;for(let i=0;i<k;i++)for(let j=0;j<n;j++)d+=G[i][j]!==((A[i]+j)%11);if(!d)orig++;
   distances[d]=(distances[d]||0)+1;
   const W=find();if(d&&(!closest||closest.d>d))closest={d,rows:G.map(x=>Array.from(x)),W};
   if(!nativeWitness.length && !G.every((x,i)=>x.every((c,j)=>c===(A[i]+j)%11)))nativeWitness=[G.map(x=>Array.from(x)),W];
   return;
  }
  const required=1<<t;
  assert.ok(E[0]&required);E[0]^=required;G[t][0]=A[t];
  function col(j,used){
   if(j===n){row(t+1);return;}
   let options=E[j];
   while(options){const b=options&-options,a=pc(b),z=(A[a]+j)%n,d=1<<z;options^=b;
       if(used&d)continue;E[j]^=b;G[t][j]=z;col(j+1,used|d);E[j]^=b;}
  }
  col(1,1<<A[t]);E[0]^=required;
 }
 row(0);
 assert.equal(orig,1);
 return {squares,orig,nodes,choices,nativeWitness,distances,closest};
}
const k=Number(process.argv[2]||4);
for(const [A,orbit] of orbits(k)){
 const tab=addCompletion(A);let total=check(A,tab);
 console.log(JSON.stringify({A,orbit,tab:tab.stats,...total}));
}
