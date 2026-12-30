"use strict";
// Full explicit 8-row extension of max alternating sixth overflow.
// Synchronized for odd k only; no literal center-two origin is asserted.
const assert=require("node:assert/strict"),crypto=require("node:crypto"),mod=(x,n)=>((x%n)+n)%n;
function gcd(a,b){return b?gcd(b,a%b):a}function lcm(a,b){return a/gcd(a,b)*b}
const pop=x=>{let c=0;while(x){x&=x-1n;c++;}return c;};
function model(k){
 const m=4*k,d=m+1,S=m+2,L=m+3,T=m+4,P=lcm(2*m,2*T);
 const f=[
  x=>x+(mod(x,2*m)<m?m:-m),
  x=>x+(mod(x,2*m)<m?-m:m),
  x=>x+(x%2===0?d:-d),
  x=>x+(mod(x,4)<2?S:-S),
  x=>x+([L,d,-d,-L][mod(x,4)]),
  x=>x+(mod(x,2*T)<T?T:-T),
  x=>x+(mod(x,2*T)<T?[-L,-L,-L,d]:[-d,L,L,L])[mod(x,4)],
  x=>x+(mod(x,4)<2?-S:S)
 ],cap=[m,m,d,S,L,T,L,S],births=Array(8).fill(0),over=[],hash=crypto.createHash("sha256");
 let mask=f.map((g,i)=>{let w=0n;for(let x=-cap[i];x<0;x++){let y=g(x);if(y>=0){let v=1n<<BigInt(y);assert(!(w&v));w|=v;}}return w;});
 const seeds=mask.slice(),cross=seeds.map(pop);
 assert.deepEqual(cross,[0,m,m/2,m/2,m/2,0,3*(k+1),2*(k+1)]);
 let energy=new Set();
 const profile=()=>{
  let e=[],a=[];for(let g=0;g<T+1;g++){let v=mask.reduce((z,w)=>z+Number(w>>BigInt(g)&1n),0),r=g<m?4:Math.max(0,L-g);a.push(v);e.push(v-r);}
  return {a,e,E:e.reduce((z,v)=>z+Math.abs(v),0)};
 };
 const first=profile();assert.deepEqual(first.e,Array.from({length:T+1},(_,g)=>g<=m&&g%4===0?-1:0));
 for(let x=0;x<P;x++){
  energy.add(profile().E);
  let lower=new Set(Array.from({length:2*m-1},(_,i)=>x-m+1+i)),blocked=(1n<<BigInt(m))-1n;
  for(let i=0;i<8;i++){
   let g=f[i],y=g(x),gap=y-x;
   assert.equal(g(y),x);assert.equal(g(x+P),y+P);assert(!lower.has(y));assert(Math.abs(gap)<=cap[i]);
   if(y>x){
    for(let z=x-cap[i];z<y;z++)if(!lower.has(z))assert(g(z)<x,JSON.stringify({m,i,x,z,y}));
    births[i]++;if(i===5)over.push(x);
   }
   if(mask[i]&1n)assert(gap<0);else{
    assert(gap>0);let z=mask[i]|blocked,b=(z+1n)&~z;assert.equal(b,1n<<BigInt(gap));mask[i]|=b;blocked|=b;
   }
   mask[i]>>=1n;assert.equal(pop(mask[i])%2,(cross[i]+x+1)%2);
   lower.add(y);let buf=Buffer.alloc(4);buf.writeInt32BE(gap);hash.update(buf);
  }
 }
 assert.deepEqual(mask,seeds);assert(births.every(x=>x===P/2));
 assert.deepEqual([...energy],[k+1]);assert.equal(over.length,P/2);assert(over.every(x=>mod(x,2*T)<T));
 let synchronized=cross.every(x=>x%2===0);assert.equal(synchronized,k%2===1);
 return {k,m,T,P,synchronized,cross,seed:seeds.map(String),births,E:[...energy],sixthOvershoots:over.length,digest:hash.digest("hex")};
}
for(let k of [1,2,3,4,5,7,9,15,25])console.log(JSON.stringify(model(k)));
