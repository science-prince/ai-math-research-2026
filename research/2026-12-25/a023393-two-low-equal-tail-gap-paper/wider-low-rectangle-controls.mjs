// Node 18+, exact arithmetic controls for the V626 widened low-radius rectangle.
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
const A=R(99n,250n), t=R(127n,200n), C=R(377n,250n);
const low1=R(69n,50n), low2=R(73n,50n), E=R(16n,5n), c=R(74n,25n), K=R(383n,100n);
const dNear=R(603n,1000n), dHigh=R(27n,50n);
const cosLower=(x,n)=>{
  let s=R(0n);
  for(let j=0;j<=n;++j)s=add(s,mul(pow(x,2*j),R(j%2===0?1n:-1n,fac(2*j))));
  return s;
};
const q=(x,y)=>div(sub(add(sq(x),sq(y)),R(4n)),scale(mul(x,y),2));
const phaseGates=[
  ["low mutual",C,5,q(low2,low2)],
  ["low-medium",A,3,q(low1,E)],
  ["medium mutual",t,3,q(E,E)],
  ["near low contact",dNear,3,R(41n,50n)],
  ["seventh contact",dHigh,3,R(857n,1000n)]
].map(([tag,ang,n,cap])=>({tag,angle:fmt(ang),degree:2*n,cosineCap:fmt(cap),
  certifiedMargin:positive(sub(cosLower(ang,n),cap))}));
const endpointGates=[
  [low1,c,R(41n,50n)],[low2,c,R(41n,50n)],
  [c,K,R(857n,1000n)],[E,K,R(857n,1000n)]
].map(([x,y,B])=>({x:fmt(x),y:fmt(y),cap:fmt(q(x,y)),marginBelowTarget:positive(sub(B,q(x,y)))}));
const maxLowArc=sub(piUpper,C);
const maxInnerGap=sub(maxLowArc,scale(A,2));
const maxCrossGap=sub(piUpper,scale(add(A,t),2));
const verifyNonnegative=x=>{if(x[0]<0n)throw Error("negative budget");return fmt(x);};
const arcGates={
  piUpperStrictMargin:positive(sub(piUpper,piHi)),
  initialClosestLowSlack:positive(sub(C,div(piUpper,R(3n)))),
  qAtRadiusTwoSlack:positive(sub(R(1n,2n),mul(low2,R(1n,4n)))),
  equalizeSlack:positive(sub(R(2n),sub(E,div(R(4n),E)))),
  threeMediumObstructionMargin:positive(sub(scale(add(A,t),2),maxLowArc)),
  mediumFlankSlack:verifyNonnegative(sub(dNear,sub(maxLowArc,add(A,t)))),
  maxInnerGap:fmt(maxInnerGap),maxCrossGap:fmt(maxCrossGap),
  innerNearestSlack:verifyNonnegative(sub(scale(dHigh,2),maxInnerGap)),
  crossNearestSlack:verifyNonnegative(sub(scale(dHigh,2),maxCrossGap))
};
console.log(JSON.stringify({scope:"V626 pointwise rational controls only; not Lean, atlas, or original theorem",
  phaseGates,endpointGates,arcGates},null,2));
