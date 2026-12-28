"use strict";
function C(n,k) {
 if(k<0||k>n)return 0n;
 k=Math.min(k,n-k);let z=1n;
 for(let j=1;j<=k;j++)z=z*BigInt(n-j+1)/BigInt(j);
 return z;
}
const T=(n,k)=>k<0?0n:C(n,k)*C(k,Math.floor(k/2));
function B(n,k){let z=0n;while(k>=0){z+=T(n,k);k=Math.ceil(k/2)-2;}return z;}
function scaled(num,den,n){
 const q=Math.floor(n/3), r=n%3, bits=63n;
 const exactFloor=(num<<BigInt(q+Number(bits)))/den;
 return Number(exactFloor)/2**Number(bits)*2**(r/3);
}
const theory=[Math.sqrt(2)/8,Math.sqrt(2)*(4**(-7/3)+4**(-4/3)),2*Math.sqrt(2)*4**(-5/3)];
for(const m of [16,32,64,128,256,512,1024]){
 for(let r=0;r<3;r++){
  const n=3*m+r, a=Math.floor((n+1)/3), w=Math.floor(n/3), c=Math.floor((n+2)/3);
  if (a+w+c!==n)throw Error("bad margins");
  const P=C(n,a)*C(n-a,w), first=T(n,a-2)+T(n,c-2), bonus=B(n,a-2)+B(n,c-2);
  if(!(bonus>=first&&first>0n))throw Error("bad exact decomposition");
  const x=scaled(bonus,P,n),y=scaled(bonus-first,P,n);
  const rel=(x/theory[r])-1;
  if(!(Math.abs(rel)<10/n))throw Error("finite comparison exceeded chosen replay window");
  console.log("N",n,"RES",r,"SCALED",x.toPrecision(13),"TARGET",theory[r].toPrecision(13),"REL",rel.toExponential(8),"LATER_FLOORED_SCALED",y.toExponential(7));
 }
}
console.log("FINITE_ASSERTIONS_OK",21);
