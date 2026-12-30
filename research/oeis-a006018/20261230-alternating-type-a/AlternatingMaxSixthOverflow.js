"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto"),mod=(x,n)=>(x%n+n)%n;
function gcd(a,b){return b?gcd(b,a%b):a}function lcm(a,b){return a/gcd(a,b)*b}
const pop=x=>{let c=0;while(x){x&=x-1n;c++;}return c;};
function model(m){
 assert(m>=4&&m%4===0);let d=m+1,S=m+2,L=m+3,T=m+4,P=lcm(2*m,2*T);
 const f=[
  x=>x+(mod(x,2*m)<m?m:-m),
  x=>x+(mod(x,2*m)<m?-m:m),
  x=>x+(x%2===0?d:-d),
  x=>x+(mod(x,4)<2?S:-S),
  x=>x+([L,d,-d,-L][mod(x,4)]),
  x=>x+(mod(x,2*T)<T?T:-T)
 ],cap=[m,m,d,S,L,T],births=Array(6).fill(0),over=[],hash=crypto.createHash("sha256");
 let mask=f.map((g,i)=>{let w=0n;for(let x=-cap[i];x<0;x++){let y=g(x);if(y>=0)w|=1n<<BigInt(y);}return w;});
 let seeds=mask.slice();assert.deepEqual(seeds.map(pop),[0,m,m/2,m/2,m/2,0]);
 for(let x=0;x<P;x++){
  let lower=new Set(Array.from({length:2*m-1},(_,i)=>x-m+1+i)),blocked=(1n<<BigInt(m))-1n;
  for(let i=0;i<6;i++){
   let g=f[i],y=g(x),gap=y-x;
   assert.equal(g(y),x);assert.equal(g(x+P),y+P);assert(!lower.has(y));assert(Math.abs(gap)<=cap[i]);
   if(y>x){
    for(let z=x-cap[i];z<y;z++)if(!lower.has(z))assert(g(z)<x,JSON.stringify({m,i,x,z,y}));
    births[i]++;
    if(i===5)over.push(x);
   }
   if(mask[i]&1n)assert(gap<0);else{
    assert(gap>0);let z=mask[i]|blocked,b=(z+1n)&~z;assert.equal(b,1n<<BigInt(gap));mask[i]|=b;blocked|=b;
   }
   mask[i]>>=1n;assert.equal(pop(mask[i])%2,(x+1)%2);
   lower.add(y);let buf=Buffer.alloc(4);buf.writeInt32BE(gap);hash.update(buf);
  }
 }
 assert.deepEqual(mask,seeds);assert(births.every(x=>x===P/2));
 assert.equal(over.length,P/2);assert(over.every(x=>mod(x,2*T)<T));
 return {m,T,P,cross:seeds.map(pop),seed:seeds.map(String),births,sixthOvershoots:over.length,digest:hash.digest("hex")};
}
for(let m of [4,8,12,16,20,24,28,32,40,60,80,100])console.log(JSON.stringify(model(m)));
