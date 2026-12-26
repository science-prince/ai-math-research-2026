// Node 18+, exact arithmetic controls for the V619 robust low-radius rectangle.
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
const a=R(211n,500n),t=R(127n,200n),c=R(781n,500n);
const cosLower=(x,n)=>{
  let s=R(0n);
  for(let j=0;j<=n;++j)s=add(s,mul(pow(x,2*j),R(j%2===0?1n:-1n,fac(2*j))));
  return s;
};
const q=(x,y)=>div(sub(add(sq(x),sq(y)),R(4n)),scale(mul(x,y),2));
const low1=R(141n,100n),low2=R(71n,50n),e=R(16n,5n),lower=R(77n,25n),high=R(19n,5n);
const phaseGates=[
  ["low mutual",c,5,q(low2,low2),"41/5041"],
  ["low-medium",a,3,q(low1,e),"27427/30080"],
  ["medium mutual",t,3,q(e,e),"103/128"]
].map(([tag,ang,n,b,id])=>{
  if(fmt(b)!==id)throw Error("wrong exact cosine cap");
  return {tag,angle:fmt(ang),degree:2*n,cosineCap:fmt(b),certifiedMargin:positive(sub(cosLower(ang,n),b))};
});
const squaredChecks=[[low1,lower],[low2,lower],[lower,high],[e,high]].map(([x,y])=>{
  const cap=q(x,y);
  if(cap[0]<0n)throw Error("unexpected negative cap");
  return {x:fmt(x),y:fmt(y),cosineCap:fmt(cap),
          marginToThreeQuarters:positive(sub(R(3n,4n),sq(cap)))};
});
const boxGeometryGates={
  piEnclosureWidth:positive(sub(piHi,piLo)),
  piLoMinusThree:positive(sub(piLo,R(3n))),
  chosenUpperMinusPiHi:positive(sub(piUpper,piHi)),
  twoLowSitesClosest:positive(sub(c,mul(piUpper,R(1n,3n)))),
  impossibleThreeMidPerArc:positive(sub(add(add(scale(a,2),scale(t,2)),c),piUpper)),
  interiorGapAtMostThirdTurn:positive(sub(add(c,scale(a,2)),mul(piUpper,R(2n,3n)))),
  exteriorFlankAtMostSixthTurn:positive(sub(add(add(a,t),c),mul(piUpper,R(5n,6n)))),
  equalizationSupport:positive(sub(R(2n),sub(e,div(R(4n),e))))
};
console.log(JSON.stringify({scope:"paper rational controls only, not Lean or actual atlas replay",
  phaseGates,squaredChecks,boxGeometryGates},null,2));
