"use strict";
const assert=require("node:assert/strict");
const b=x=>x===0?2:x===2?0:x;
const R=257,end=30000,EV=(1n<<BigInt(2*R+8))/3n;
let u=Array.from({length:R},(_,i)=>1n<<BigInt(b(i))),first=[],neg=0,mins=Array(R).fill(9999),lastZero=Array(R).fill(-1);
function pop(x){let a=0;while(x){x&=x-1n;a++;}return a;}
for(let x=1;x<end;x++){
 let fl=Math.max(0,x-R);
 if(!(x%2)){
  let sum=0;
  for(let i=0;i<R;i++){
   let w=i===0?(x<=2?1n:0n):(u[i]>>BigInt(x-fl));
   sum+=pop(w&EV)-pop(w&~EV);
   if(sum<0){neg++;if(first.length<10)first.push([x,i,sum]);}
   if(x>i+3){mins[i]=Math.min(mins[i],sum);if(sum===0)lastZero[i]=x;}
  }
 }
 let row=1n<<BigInt(b(x)-fl);
 for(let i=1;i<R;i++){let z=u[i]|row,v=(z+1n)&~z;u[i]|=v;row|=v;}
 if(x>=R)u=u.map(w=>w>>1n);
}
console.log(JSON.stringify({center:2,colorPrefixMax:R-1,evenCuts:[2,end-2],checkedPrefixCutPairs:(end/2-1)*R,negative:neg,first,target:mins.map((v,i)=>[i,v,lastZero[i]]).filter(x=>x[0]>=9&&x[0]%8===1)}));
