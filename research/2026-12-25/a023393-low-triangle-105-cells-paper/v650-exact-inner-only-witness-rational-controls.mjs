// Node 18+, exact arithmetic controls for the V649 exact feasible inner-only witness.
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
const radii=[1000,1750,3195,3195,3195,3195,3770];
const phases=[0,500,103,307,693,897,500];
const pLo=R(3141592653n,10n**9n);
const piLowerSlack=positive(sub(piLo,pLo));
const qPair=(x,y)=>div(sub(add(sq(x),sq(y)),R(4n)),scale(mul(x,y),2));
const cosUpper=x=>add(sub(R(1n),mul(sq(x),R(1n,2n))),mul(pow(x,4),R(1n,24n)));
const tests=[];
for(let i=0;i<7;++i)for(let j=i+1;j<7;++j){
  const r=m(radii[i]),s=m(radii[j]);
  const radial=sub(s,r);
  const delta=Math.abs(phases[i]-phases[j]), nearest=Math.min(delta,1000-delta);
  if(radial[0]>=2n*radial[1]){
    tests.push({pair:[i,j],nearestTicks:nearest,reason:"radial",margin:fmt(sub(radial,R(2n)))});
    continue;
  }
  const cap=qPair(r,s);
  if(nearest===500){
    tests.push({pair:[i,j],nearestTicks:nearest,reason:"orthogonal",margin:positive(cap)});
    continue;
  }
  if(nearest<=0||nearest>=500)throw Error("incorrect nonradial pocket");
  const b=cosUpper(mul(pLo,m(nearest)));
  tests.push({pair:[i,j],nearestTicks:nearest,reason:"Taylor cap",margin:positive(sub(cap,b))});
}
const counts={};
for(const t of tests)counts[t.reason]=(counts[t.reason]??0)+1;
if(tests.length!==21||counts.radial!==6||counts.orthogonal!==1||counts["Taylor cap"]!==14||
   radii.some((r,i)=>r<1000||(i>0&&r<radii[i-1]))||phases[1]!==phases[6]||radii[6]<3740||radii[6]>=3785)
 throw Error("witness scope mismatch");
console.log(JSON.stringify({scope:"exact seven inner antipodal pairs only; no saturated outer rays, not a counterexample to A023393",
  radiusScale:1000,phaseTicksInHalfTurn:1000,radii,phases,piLowerSlack,counts,tests},null,2));
