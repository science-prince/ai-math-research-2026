"use strict";
// Specific m=4 abstract counterexample to unconditional eight-row synchronization.
// The original center-two origin is NOT used.
const assert=require("node:assert/strict"),crypto=require("node:crypto");
const m=4,d=5,S=6,L=7,T=8,P=72,mod=(x,n)=>(x%n+n)%n;
const signed7=[-7,-7,-7,7,-7,-7,-7,5,7,7,-7,7,-5,7,7,-7,-7,7,-7,7,-7,-7,7,7,-7,7,-7,7,7,-7,-7,5,-7,7,-7,-7,-5,7,7,7,-7,7,7,7,-7,-7,-7,7,-7,-7,-7,7,7,7,-7,7,7,7,-7,-7,-7,7,-7,-7,-7,7,7,7,-7,7,7,7];
const live8=new Set([9,10,14,15,16,19,20,21,25,26,36,41,51,56,66,71]);
const O=x=>live8.has(mod(x,P));
const N=x=>mod(x,12)===0?x-d:x+L,R=x=>mod(x,12)===S+1?x+d:x-L;
const H7=x=>x+signed7[mod(x,P)],F=x=>H7(x)===N(x)?R(x):N(x);
const H8=x=>O(x)?x+T:O(x-T)?x-T:F(x);
const fs=[
 x=>x+(mod(x,8)<4?4:-4),
 x=>x+(mod(x,8)<4?-4:4),
 x=>x+(x%2===0?5:-5),
 x=>{let r=mod(x,12);return x+(r<2?6:r===6||r===7?-6:x%2===0?-5:5);},
 x=>{let r=mod(x,12);return x+(r===0?7:r===7?-7:r===1?5:r===6?-5:r<6?6:-6);},
 x=>x+(mod(x,12)<6?-6:6),H7,H8
];
function pending(i,x){let a=new Set();for(let y=x;y<x+T;y++)if(fs[i](y)<x)a.add(y);return a;}
let a=fs.map((_,i)=>pending(i,0)),seed=a.map(s=>[...s]),hash=crypto.createHash("sha256");
const max=[4,4,5,6,7,6,7,8],births=Array(8).fill(0),over=[];
function sameSet(a,b){assert.equal(a.size,b.size);for(let x of a)assert(b.has(x));}
for(let x=0;x<P;x++){
 assert(H7(x)===N(x)||H7(x)===R(x));
 assert.equal(F(F(x)),x);
 assert.equal(O(x),O(F(x+T))); // complete T8 invariance
 assert(!(O(x)&&O(x-T)));     // independent union
 let lower=new Set(Array.from({length:2*m-1},(_,i)=>x-m+1+i));
 for(let i=0;i<8;i++){
  const y=fs[i](x),delta=y-x;
  assert.equal(fs[i](y),x);assert.equal(fs[i](x+P),y+P);
  assert(Math.abs(delta)>=m && Math.abs(delta)<=max[i]);assert(!lower.has(y));
  if(a[i].has(x)){assert(y<x);a[i].delete(x);}
  else{
   assert(y>x);
   for(let z=x-T;z<y;z++)if(!lower.has(z))assert(fs[i](z)<x,JSON.stringify({i,x,z,y}));
   let v=x;while(lower.has(v)||a[i].has(v))v++;assert.equal(v,y);a[i].add(y);births[i]++;
   if(i===7&&delta===T)over.push(x);
  }
  lower.add(y);sameSet(a[i],pending(i,x+1));assert.equal(a[i].size%2,(x+1)%2);
  let buf=Buffer.alloc(1);buf.writeInt8(delta);hash.update(buf);
 }
}
for(let i=0;i<8;i++)assert.deepEqual([...a[i]].map(y=>y-P).sort((x,y)=>x-y),seed[i]);
assert.deepEqual(births,Array(8).fill(P/2));
assert.deepEqual(over,[...live8]);
// Separate direct least-zero bit recurrence, with absolute independent seed.
const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
let b=fs.map(f=>{let w=0;for(let x=-T;x<0;x++){let y=f(x);if(y>=0){assert(!(w&(1<<y)));w|=1<<y;}}return w});
let seedBits=b.slice(),bHash=crypto.createHash("sha256");
assert.deepEqual(seedBits,[0,15,10,20,0,63,119,141]);
for(let x=0;x<P;x++){
 let block=(1<<m)-1;
 for(let i=0;i<8;i++){
  let delta=fs[i](x)-x;
  if(b[i]&1)assert(delta<0);
  else{let z=b[i]|block,v=(z+1)&~z;assert.equal(31-Math.clz32(v),delta);block|=v;b[i]|=v;}
  b[i]>>>=1;assert.equal(pop(b[i])%2,(x+1)%2);
  let buf=Buffer.alloc(1);buf.writeInt8(delta);bHash.update(buf);
 }
}
assert.deepEqual(b,seedBits);
let dig=hash.digest("hex"),bd=bHash.digest("hex");assert.equal(dig,bd);
const least=f=>{for(let p=1;p<=P;p++)if(P%p===0&&Array.from({length:P},(_,x)=>f(x+p)-(x+p)===f(x)-x).every(Boolean))return p};
assert.equal(least(H7),P);assert.equal(least(H8),P);
console.log(JSON.stringify({m,S,L,T,P,H7Least:least(H7),H8Least:least(H8),seedBits,cross:seedBits.map(pop),births,over,first7AllCompact:true,paired:true,greedyPhysical:true,greedyBits:true,digest:dig}));
