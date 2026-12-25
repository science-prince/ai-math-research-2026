// Node 18+, exact arithmetic controls for the V646 only-larger-low pocket and stronger second-radius cap.
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){const c=a%b;a=b;b=c;}return a;};
const R=(p,q=1n)=>{if(q<=0n)throw Error("denominator");const g=gcd(p,q);return [p/g,q/g];};
const add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const neg=a=>[-a[0],a[1]], sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]), div=(a,b)=>R(a[0]*b[1],a[1]*b[0]);
const sq=a=>mul(a,a), scale=(a,k)=>mul(a,R(BigInt(k)));
const pow=(a,n)=>R(a[0]**BigInt(n),a[1]**BigInt(n));
const fmt=a=>a[1]===1n?a[0].toString():a[0]+"/"+a[1];
const fac=n=>Array.from({length:n},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n);
function positive(x){if(x[0]<=0n)throw Error("failed strict sign: "+fmt(x));return fmt(x);}
function atanBracket(z,n){
  let a=R(0n);
  for(let j=0;j<n;++j)a=add(a,mul(pow(z,2*j+1),R(j%2===0?1n:-1n,BigInt(2*j+1))));
  const next=add(a,mul(pow(z,2*n+1),R(n%2===0?1n:-1n,BigInt(2*n+1))));
  return n%2===0?[a,next]:[next,a];
}
const z=R(1n,5n),y=R(1n,239n);
const doubleTan=t=>div(scale(t,2),sub(R(1n),sq(t)));
const four=doubleTan(doubleTan(z));
if(fmt(div(sub(four,y),add(R(1n),mul(four,y))))!=="1")throw Error("Machin tangent identity");
const [p5lo,p5hi]=atanBracket(z,10),[p239lo,p239hi]=atanBracket(y,5);
const piLo=sub(scale(p5lo,16),scale(p239hi,4)),piHi=sub(scale(p5hi,16),scale(p239lo,4));
const piUpper=R(1571n,500n);
const q=(x,y)=>div(sub(add(sq(x),sq(y)),R(4n)),scale(mul(x,y),2));
const cs=(x,n)=>{let v=R(0n);for(let j=0;j<=n;++j)v=add(v,mul(pow(x,2*j),R(j%2===0?1n:-1n,fac(2*j))));return v;};
const m=x=>R(BigInt(x),1000n);
const E=m(3195),K=m(3796),t=R(1273n,2000n),uA=m(526);
const certify=(qCap,angle,n)=>({angle:fmt(angle),cap:fmt(qCap),margin:positive(sub(cs(angle,n),qCap))});
const loB1=m(428),loB2=m(515),loB3=m(617),nearB=m(775);
const ca=m(1263),bSmall=m(1550),cB=m(2740),uSmall=m(532),uGeneric=m(320),A=m(256),C=m(1475);
const upperInside=B=>sub(piUpper,scale(add(B,t),2));
const checks={
  acuteForcesMinLow123:positive(sub(R(4n),add(sq(ca),sq(bSmall)))),
  smallBinLowToMid:certify(q(ca,E),A,3),
  smallBinNearBSlack:positive(sub(nearB,sub(sub(sub(piUpper,C),A),t))),
  smallBinNewRadiusFirstEndpoint:certify(q(m(1414),cB),nearB,3),
  smallBinNewRadiusSecondEndpoint:certify(q(bSmall,cB),nearB,3),
  smallBinHighContactFirst:certify(q(cB,K),uSmall,3),
  smallBinHighContactSecond:certify(q(E,K),uSmall,3),
  smallBinInteriorGapObstruction:positive(sub(add(uA,uSmall),upperInside(loB1))),
  allOtherHighContactFirst:certify(q(m(2000),K),uGeneric,3),
  allOtherHighContactSecond:certify(q(E,K),uGeneric,3),
  allOtherInteriorGapObstruction:positive(sub(add(uA,uGeneric),upperInside(loB2))),
  strongerSecondRadiusCapObstruction:positive(sub(add(scale(t,3),scale(loB3,2)),piUpper))
};
console.log(JSON.stringify({scope:"V646 exact angular and gap controls for the smaller-low residual only; not Lean or original",checks},null,2));
