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

function prune(A, comp) {
 const k=A.length, Grid=Array.from({length:k},()=>new Uint8Array(n));
 const used=new Uint16Array(k), H=Array.from({length:n},(_,c)=>A.map(a=>(a+c)%n));
 const nMask=1<<k,F=nMask-1;
 const opt=Array.from({length:n},(_,c)=>Uint8Array.from({length:N},(_,u)=>
   H[c].reduce((m,s,i)=>m|((u>>s&1)?0:1<<i),0)));
 let nodes=0,test=0,partial=0,proofs=0,literalChecks=0;
 const visits=Array(n+1).fill(0), safe=Array(n+1).fill(0);
 const shiftsByRow=A.map((_,i)=>1<<i), colsA=Uint8Array.from(R);
 const Witness=new Int8Array(k).fill(-1); let exDeadAt=null;
 // Deterministic prefix of consecutive columns at j; ties vary only search order.
 function find(j){
  const mask=(1<<j)-1;
  function dive(r,U,V){
   if(r===k){const i=comp.ix[U], t=comp.ix[V];assert.ok(i>=0&&t>=0);
     const id=i*comp.M.length+t;return comp.cnt[id]>0?id:-1;}
   let B=mask&~U;
   while(B){const b=B&-B,c=pc(b),s=Grid[r][c],ds=1<<s;B^=b;if(V&ds)continue;
     Witness[r]=c;const z=dive(r+1,U|b,V|ds);if(z>=0)return z;
   }
   return -1;
  }
  return dive(0,0,0);
 }
 function verify(j,id){
  let pos=comp.path[id]; const P=Array(n).fill(-1);
  A.forEach((r,i)=>{P[r]=Witness[i];assert.ok(Witness[i]<j);});
  for(let t=comp.B.length-1;t>=0;t--){P[comp.B[t]]=pos%11;pos=Math.floor(pos/11);}
  let U=0,V=0;
  for(const r of R){const c=P[r],i=A.indexOf(r),s=i<0?(r+c)%n:Grid[i][c];
    const b=1<<c,d=1<<s;assert.ok(c>=0&&!(U&b)&&!(V&d));U|=b;V|=d;}
  assert.equal(U,full);assert.equal(V,full);literalChecks++;
 }
 function extend(j){
   visits[j]++;nodes++;
   if(j>=k){
     test++;const id=find(j);
     if(id>=0){verify(j,id);proofs++;safe[j]++;return;}
     partial++;
     if(j===n)assert.fail('actual counterexample: '+JSON.stringify(Grid.map(t=>Array.from(t))));
   }
   const O=Array.from(used,(u,i)=>[opt[j][u],i]).sort((a,b)=>pop[a[0]]-pop[b[0]]);
   function assign(z,Q){
      if(z===k){extend(j+1);return;}
      const [B,r]=O[z];let P=B&~Q;
      while(P){const b=P&-P,i=pc(b),s=H[j][i],d=1<<s;P^=b;
        used[r]|=d;Grid[r][j]=s;assign(z+1,Q|b);used[r]^=d;
      }
   }
   assign(0,0);
 }
 for(let r=0;r<k;r++){Grid[r][0]=A[r];used[r]=1<<A[r];}
 extend(1);
 return {nodes,test,partial,proofs,literalChecks,visits,safe};
}
const k=Number(process.argv[2]||5),select=process.argv[3]===undefined?-1:Number(process.argv[3]);
let oi=-1;
for(const [A,orbit] of orbits(k)){
 if(++oi!==select&&select>=0)continue;
 const tab=addCompletion(A);let total=prune(A,tab);
 console.log(JSON.stringify({A,orbit,tab:tab.stats,...total}));
}
