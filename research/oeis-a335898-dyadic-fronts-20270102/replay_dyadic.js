#!/usr/bin/env node
'use strict';
// Independent state update keeps child values instead of predecessor terms.
const {createHash}=require('node:crypto');
const N=32000000,a=new Uint8Array(N+1);
let b0=1,b1=1;
a[1]=a[2]=1;
for(let n=3;n<=N;n++){
  const v=b0+b1;
  if(!(v>0 && v<256))throw Error('width');
  a[n]=v;
  b0=b1;
  b1=a[Math.floor(n/v)];
  if(!b1)throw Error('nonpositive child');
}
console.log('prefix N='+N+' sha256='+createHash('sha256').update(a).digest('hex'));
const first=new Map(),small=new Map(),exceed=new Map();
const ks=[2,3,4,5,6], vs=ks.map(k=>2**k);
for(let i=1;i<=N;i++){
  const z=a[i];
  if(!first.has(z))first.set(z,i);
  for(let v of vs){
    if(z<v)small.set(v,i);
    if(z>v&&!exceed.has(v))exceed.set(v,i);
  }
}
let d=13,q=28,t=8;
for(let k of ks){
  let v=2**k;
  if(small.get(v)!==d||exceed.get(v)!==q+1)throw Error('front '+k);
  for(let j=d+1;j<=q;j++) if(a[j]!==v)throw Error('flat '+k);
  if(k>=3){
    if(a[d-2]!==v||a[d-1]!==v-1||a[d]!==v-1||a[d+1]!==v)
      throw Error('left signs '+k);
    for(let j=0;j<=2*v;j++)
      if(a[q+j]!==v+Number(j%3!==0))throw Error('right '+k);
  }else if(a[q+1]!==v+1||a[q+2]!==v+1||a[q+3]!==v)throw Error('base right');
  console.log('k='+k+' value='+v+' T='+t+' D='+d+' first_above='+(q+1)+
    ' plateau='+(d+1)+'..'+q+' len='+(q-d));
  if(k>=3&&k<=5){
    const B=2*v*(d-1),E=2*v*(d+1);
    for(let j=0;j<4*v;j++)
      if(a[B+j]!==2*v-Number(j%3!==0))throw Error('left '+k);
    if(a[E]!==2*v-1||a[E+1]!==2*v-Number(k%2===0)||a[E+2]!==2*v)
      throw Error('left tails '+k);
  }
  d=(k===2?111:2*v*(d+1)+Number(k%2===0));
  q=2*v*(q+1);t*=2*v;
}
const v=64, oldD=3672192, BB=2*v*(oldD-1), EE=2*v*(oldD+1);
for(let x of [v,v+1,2*v-1,2*v]){
   let u=x,w=x,last=0;
   for(let i=BB;i<=EE+2;i++){
      let z=a[Math.floor((i-1)/w)]+a[Math.floor((i-2)/u)];
      if(z<2*v)last=i;
      u=w;w=z;
   }
   if(last!==d)throw Error('unscanned collar');
}
console.log('local_k7 D='+d+' independent_choices=4 old_prefix_only=1');
if(first.size!==95||![...Array(95)].every((_,i)=>first.has(i+1))) throw Error('values');
console.log('exact_prefix_values=1..95 last_new='+Math.max(...first.values()));
console.log('INDEPENDENT_CHILD_CACHE_REPLAY_EXIT0');
