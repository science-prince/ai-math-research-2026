"use strict";
// Bit-first-free replay of the all-eight explicit abstract family.
const assert=require("node:assert/strict"),crypto=require("node:crypto");
const mod=(x,n)=>((x%n)+n)%n;
function gap(m,i,x){
 const s=m+2,l=s+1,d=s-1,r=mod(x,2*s);
 switch(i){
 case 0:return mod(x,2*m)<m?m:-m;
 case 1:return mod(x,2*m)<m?-m:m;
 case 2:return x%2===0?d:-d;
 case 3:return r<2?s:r===s||r===s+1?-s:x%2===0?-d:d;
 case 4:return r===0?l:r===s+1?-l:r===1?d:r===s?-d:r<s?s:-s;
 case 5:return r<s?-s:s;
 case 6:return r===0?-d:r===s+1?d:x%2===0?l:-l;
 case 7:return x%2===0?-l:l;
 }
}
function pop(w){let p=0;for(;w;w&=w-1n)p++;return p;}
function replay(m){
 const S=m+2,L=m+3,P=m*S;
 // Build anchor by enumerating prior origins (different from Python's future-site projection).
 let a=Array(8).fill(0n);
 for(let i=0;i<8;i++)for(let x=-L;x<0;x++){
   let y=x+gap(m,i,x);
   if(y>=0){let v=1n<<BigInt(y);assert(!(a[i]&v));a[i]|=v;}
 }
 const seed=a.slice(),cross=a.map(pop),h=crypto.createHash("sha256"),
       maxgap=Array(8).fill(0),births=Array(8).fill(0);
 assert.deepEqual(cross,[0,m,m/2,m/2,0,S,S/2+1,S/2+1]);
 for(let x=0;x<P;x++){
   let blocked=(1n<<BigInt(m))-1n;
   for(let i=0;i<8;i++){
     let d=gap(m,i,x);
     if(a[i]&1n){assert(d<0);}
     else{
       let z=a[i]|blocked,v=(z+1n)&~z;
       let b=0;for(let w=v;w>1n;w>>=1n)b++;
       assert.equal(b,d);a[i]|=v;blocked|=v;
       births[i]++;maxgap[i]=Math.max(maxgap[i],b);
     }
     a[i]>>=1n;assert.equal(pop(a[i])%2,(x+1)%2);
     let buf=Buffer.alloc(4);buf.writeInt32BE(d);h.update(buf);
   }
 }
 assert.deepEqual(a,seed);assert(births.every(x=>x===P/2));
 return {m,P,initial:seed.map(String),cross,maxgap,births,digest:h.digest("hex")};
}
for(let m of [4,8,12,16,20,24,28,32,40,60,80,100]) console.log(JSON.stringify(replay(m)));
