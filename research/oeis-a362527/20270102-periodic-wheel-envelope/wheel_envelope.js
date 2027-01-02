#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const WHEELS=[[2],[2,3],[2,3,5],[2,3,5,7],[2,3,5,7,11],[2,3,5,7,11,13],
 [2,3,5,7,11,13,17],[2,3,5,7,11,13,17,19]];
const n0=8,a0=23;
const g=(a,b)=>b===0?a:g(b,a%b);
function wheel(primes){
 const W=primes.reduce((a,p)=>a*p,1);
 const barred=new Uint8Array(W), gap=new Uint8Array(W);
 for(const p of primes)for(let j=0;j<W;j+=p)barred[j]=1;
 let last=-1, sum=0, phi=0, maxgap=0;
 for(let j=0;j<W;j++){
   if(!barred[j]){last=j;phi++;}
   assert(j-last<256);
   gap[j]=j-last;sum+=gap[j];maxgap=Math.max(maxgap,gap[j]);
 }
 assert(last===W-1 && phi===primes.reduce((a,p)=>a*(p-1),1));
 const start=n0%W;
 let residue=a0%W,total=0, pos=0, steps=0;
 const seen=new Map(), blocks=[];
 const walk=(x,r)=>{
   let q=x+r;if(q>=W)q-=W;
   const loss=gap[q];q-=loss;
   if(q<0)q+=W;
   return (q<<8)|loss;
 };
 const block=(x,callback)=>{
   let L=0;
   for(let j=0,r=start;j<W;j++,r++){
     if(r===W)r=0;
     const packed=walk(x,r);
     x=packed>>>8;
     L+=packed&255;
     if(callback)callback(packed&255);
   }
   return [x,L];
 };
 while(!seen.has(residue)) {
   assert(blocks.length<=100);
   seen.set(residue,blocks.length);
   assert(!barred[residue]);
   const [y,l]=block(residue,null);
   blocks.push([residue,y,l]);
   residue=y;
 }
 const k=seen.get(residue), C=blocks.slice(k);
 const L=C.length*W,P=C.reduce((s,z)=>s+z[2],0);
 const d=g(L,P);
 assert(Number.isSafeInteger(P*blocks.length*W*2+L*blocks.reduce((s,z)=>s+z[2],0)));
 let short=0,at=0,shortAt=0,loss=0;
 for(const [a,b,c] of blocks){
   const [B,Z]=block(a,shortfall=>{
      at++;loss+=shortfall;
      const D=P*at-L*loss;
      if(D>short){short=D;shortAt=at;}
   });
   assert(B===b&&Z===c);
 }
 const q=g(short,L);
 return {W,maxGapMinusOne:maxgap,allResidueWheelLoss:sum,n0,a0,blocks,entry:k,period:L,cycleLoss:P,
   slope:[P/d,L/d],worstTerm:[short/q,L/q],worstAt:n0+shortAt};
}
for(const primes of WHEELS) console.log(JSON.stringify(wheel(primes)));
