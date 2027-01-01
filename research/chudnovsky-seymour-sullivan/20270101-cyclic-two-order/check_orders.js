// Independent checks: direct permutation arc counts, weighted reflection
// envelopes, and explicit 3-free dense almost-intervals.
'use strict';
const assert=require('node:assert/strict');
const mod=(x,n)=>((x%n)+n)%n;
function gcd(a,b){return b?gcd(b,a%b):a;}
function arcs(n,A,u){
  let count=0;
  for(let x=0;x<n;x++)for(const s of A)
    if(mod(u*x,n)>mod(u*(x+s),n))count++;
  return count;
}
function threeFree(n,A){
  const F=new Set(A);
  if(F.has(0))return false;
  for(const a of A)for(const b of A){
    if(mod(a+b,n)===0||F.has(mod(-a-b,n)))return false;
  }
  return true;
}
function upperExactCell(p,x,k){
  const P=p-1;
  if(3*x<=P)return 8*k*P-12*k*k+12*k;
  const h=3*x-P,q=2*k-h,f=P-2*x;
  assert(h>=0 && q>=0 && q<=2*f);
  return 3*(4*x*x-(P-x)**2+4*f*f-(2*f-q)**2+4*k);
}
let reflectionVariants=0,numericCritical=0,comp=0;
for(let p=5;p<=1021;p+=2){
  const P=p-1,h=P/2;
  if(gcd(p,30)>1)comp++;
  for(let k=Math.floor(P/4)+1;3*k<=P;k++){
    const gamma=p*(h-k);
    for(let x=k;x<=Math.min(h,P-2*k);x++){
      const U=upperExactCell(p,x,k);
      const W24=Math.min(8*k*p,U);
      assert(W24*1025*p<=24*gamma*(361*(p-1)+1025));
      if(p>=83)assert(25*W24<24*9*gamma);
      reflectionVariants++;
    }
    numericCritical++;
  }
}
let denseArithmetic=0;
for(let p=409;p<=5001;p+=2){
  for(let k=Math.ceil(8*p/25);3*k<=p-1;k++){
    const D=p-3*k;
    assert(25*D<=p && 6*(D+2)<=k);
    const W18=p*p+16*p*D-21*D*D+p;
    assert(4*W18<18*p*(p-1-2*k));
    denseArithmetic++;
  }
}
const primes=[127,151,199,211,251,307,401,409,431,1009];
let count=0,noHalf=0;
const samples=[];
for(const p of primes){
  for(let D=3;25*D<=p;D++){
    if((p-D)%3)continue;
    const k=(p-D)/3;
    for(let h=1;3*h<D;h++){
      const A=[];
      for(let i=1;i<=h;i++)A.push(p-i);
      for(let s=2*h+1; s<=k+h; s++)A.push(s);
      assert.equal(A.length,k);
      assert(threeFree(p,A));
      const B=A.map(x=>mod(x*7,p));
      const inv7=Array.from({length:p-1},(_,i)=>i+1).find(i=>i*7%p===1);
      const W=arcs(p,B,inv7);assert.equal(W,A.reduce((x,y)=>x+y,0));
      const gamma=p*(p-1-2*k)/2;
      assert(2*W<gamma);
      let anyHalf=false;
      for(let u=1;u<p;u++)if(A.every(x=>mod(x*u,p)<p/2)){anyHalf=true;break;}
      if(!anyHalf){noHalf++;if(samples.length<4)samples.push([p,k,h,W,gamma]);}
      count++;
    }
  }
}
for(const p of [7,11,17,41,63,83,109,203,347,1201]){
  const k=Math.floor((p-1)/3),A=Array.from({length:k},(_,i)=>i+1);
  assert(threeFree(p,A)); const W=arcs(p,A,1);
  assert.equal(W,k*(k+1)/2);assert.equal(arcs(p,A,p-2),k*p-2*W);
}
console.log({reflectionVariants,numericCritical,ordersWithKnownCompositeFactor:comp,denseArithmetic,
  coupledNearDenseCases:count,casesWithoutAnyHalfIntervalDilation:noHalf,examples:samples});

