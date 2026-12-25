// Node 18+, exact arithmetic controls for the V644 residual low-side high exclusion.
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
const E=m(3195), K=m(3796), cA=m(2690), upperNear=m(659), uA=m(526), minB=m(428);
const t=R(1273n,2000n);
const bins=[
 {a0:1000,a1:1420,b0:1414,b1:1550,A:0,B:428,C:1475},
 {a0:1000,a1:1420,b0:1550,b1:1700,A:0,B:515,C:1381},
 {a0:1000,a1:1420,b0:1700,b1:1850,A:0,B:577,C:1293},
 {a0:1000,a1:1200,b0:1850,b1:1960,A:0,B:617,C:1294},
 {a0:1200,a1:1420,b0:1850,b1:1960,A:70,B:617,C:1230}
];
const certify=(qCap,angle,n)=>({angle:fmt(angle),cap:fmt(qCap),margin:positive(sub(cs(angle,n),qCap))});
const cases=bins.map(f=>{
 const A=m(f.A),B=m(f.B),C=m(f.C);
 const L=sub(piUpper,C);
 const near=sub(sub(L,B),t);
 return {
  range:[f.a0,f.a1,f.b0,f.b1],
  lowLow:certify(q(m(f.a1),m(f.b1)),C,5),
  largerLowMid:certify(q(m(f.b0),E),B,3),
  smallerLowMid:f.A?certify(q(m(f.a0),E),A,3):"zero lower bound",
  threeMediumMargin:positive(sub(add(add(A,B),scale(t,2)),L)),
  nearSmallerLowBound:fmt(near), nearSlack:positive(sub(upperNear,near))
 };
});
const common={
 piUpperStrictMargin:positive(sub(piUpper,piHi)),
 equalize:positive(sub(R(2n),sub(E,div(R(4n),E)))),
 bBelowTwo:positive(sub(R(2n),m(1960))),
 qLowPairBelowHalf:positive(sub(R(1n,2n),q(m(1960),m(1960)))),
 nearestLowYieldsRAboveTwo:positive(sub(R(1n,2n),div(m(1960),R(4n)))),
 midMutual:certify(q(E,E),t,3),
 smallLowRadiusCapLeftMargin:positive(sub(cs(upperNear,3),q(m(1000),cA))),
 smallLowRadiusCapRightMargin:positive(sub(cs(upperNear,3),q(m(1420),cA))),
 highRequiredLeft:certify(q(cA,K),uA,3),
 highRequiredRight:certify(q(E,K),uA,3),
 impossibleAcrossSmallerLow:positive(sub(add(scale(uA,2),add(scale(minB,2),scale(t,2))),piUpper))
};
console.log(JSON.stringify({scope:"V644 fixed 5 rectangle rational angular controls only; no Lean or whole-original statement",cases,common},null,2));
