"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto");
function audit(m){
 const S=m+2,T=S+2,limit=1<<T,lowMask=(1<<S)-1;
 const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
 const step=(a,r)=>{
  if(a&1)return [a>>>1,0];
  const allowed=r===0?[T]:r<S?[S+1,T]:r===S+1?[S-1,S,S+1,T]:[S,S+1,T];
  const g=allowed.find(g=>!(a&(1<<g)));assert(g!==undefined);
  return [(a|(1<<g))>>>1,g];
 };
 // Start at r=S: actual first half of block is the opening/parking region.
 const toA=b=>{for(let r=S;r<2*S;r++)b=step(b,r)[0];return b;};
 const toB=a=>{for(let r=0;r<S;r++)a=step(a,r)[0];return a;};
 const next=new Uint32Array(limit);
 let even=0,odd=0,loss=0,exception=0,lowOnly=0,allOddHigh=0;
 const hash=crypto.createHash("sha256");
 for(let B=0;B<limit;B++){
  let A=toA(B),C=toB(A);next[B]=C;
  let h=pop(B>>>S),b=pop(B&lowMask),ha=pop(A>>>S),p=h+b;
  assert.equal(ha,Math.max(0,h-b));
  assert.equal(pop(A),S-b+h);
  assert.equal(pop(C),p-2*Math.min(h,b));
  if(h===0&&b){
   let holes=B;
   if((B&3)===1)holes=(B^1)|2;
   assert.equal(A,lowMask^holes);
   let expect=0,leading=true;
   for(let i=0;i<S;i++){
    if(!(holes>>i&1)){leading=false;continue;}
    expect|=1<<(i+(leading?2:1));
   }
   assert.equal(C,expect);
   let first=x=>31-Math.clz32(x&-x);
   assert(first(C)>first(B));lowOnly++;
  }
  if(h===2&&b===0){assert.equal(A,limit-1);assert.equal(C,3);exception++;}
  if(h===1&&b===0){assert.equal(C,1);allOddHigh++;}
  if(p%2)odd++;else{even++;if(pop(C)<p)loss++;}
  const buf=Buffer.alloc(12);buf.writeUInt32BE(B,0);buf.writeUInt32BE(A,4);buf.writeUInt32BE(C,8);hash.update(buf);
 }
 const dist=new Int32Array(limit).fill(-1);dist[0]=0;
 let maxBlocks=0;
 for(let B=0;B<limit;B++)if(pop(B)%2===0){
  let x=B,seq=[],seen=new Set();
  while(dist[x]<0){assert(!seen.has(x));seen.add(x);seq.push(x);x=next[x];}
  let d=dist[x];for(let j=seq.length-1;j>=0;j--)dist[seq[j]]=++d;
  maxBlocks=Math.max(maxBlocks,dist[B]);
 }
 return {m,S,even,odd,lossAtOneBlock:loss,exception,lowOnly,allOddHigh,maxBlocks,digest:hash.digest("hex")};
}
for(let m of [4,8,12])console.log(JSON.stringify(audit(m)));
