
"use strict";
// Independent exact cross-product recheck of the rounded 750 geometry.
const gt=(a,b)=>a[0]*b[1]>b[0]*a[1];
const r=(n,d=1)=>[BigInt(n),BigInt(d)];
const A=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]];
const S=(a,b)=>A(a,[-b[0],b[1]]);
const M=(a,b)=>[a[0]*b[0],a[1]*b[1]];
const D=(a,b)=>[a[0]*b[1],a[1]*b[0]];
const C=(...x)=>x.reduce(M,r(1));
const L=(...x)=>x.reduce(A,r(0));
const x0=r(331,50), c0=r(3953,500), r0=r(53,8), s0=r(22911,200000);
const rp=r(67761,10000), sp=r(115007,1000000), q=r(10269,10000), T=r(229,10000);
const g=r(1689,10000), deltaR=r(77529,1500000), m0=r(13300);
const factors=[
  ["r rounding slack",C(S(rp,r0),x0),r(1)],
  ["s rounding slack",C(S(sp,s0),m0),r(6)],
  ["rank capacity",C(r0,s0,c0),r(6)],
  ["K threshold",C(m0,x0),C(r(11100),c0)],
  ["N slots",C(m0,x0,c0),L(C(r(6),c0),C(r(6),m0,x0))],
  ["Q capacity",C(r(6),q),C(rp,sp,c0)],
  ["T slab",C(r(6),T,x0),C(sp,c0)],
  ["Cauchy denominator",C(r(36),r(1689),r(1689)),C(r(10000),r(10000),q)],
  ["band count",r(8,100),L(S(q,r(1)),M(r(2),T))],
  ["archimedean main+denominator",r(13,2),C(g,r(6),c0,L(M(rp,deltaR),M(sp,L(r(4),D(deltaR,x0)))))],
  ["count",r(21,10000),L(C(r(2),r(56,5),r(1,11100)),r(1,300000000))]
];
const gcd=(a,b)=>b?gcd(b,a%b):a;
for(const [name,l,g] of factors) {
  if(!gt(l,g))throw Error(name);
  const [n,d]=S(l,g),k=gcd(n,d);
  console.log(name+" strict margin "+String(n/k)+"/"+String(d/k));
}

const reduce=([a,b])=>{let z=gcd(a<0n?-a:a,b);return [a/z,b/z];};
function expBox(x,n){
  let p=r(1),f=r(1);
  for(let k=1;k<=n;k++){
    f=reduce(D(M(f,x),r(k)));
    p=reduce(A(p,f));
  }
  const next=reduce(D(M(f,x),r(n+1)));
  const ratio=D(x,r(n+2));
  return [p,reduce(A(p,D(next,S(r(1),ratio))))];
}
const width=C(r(1,2),c0,L(r0,D(sp,x0)));
const endpoints=[
  ["log 11100 less than 9.4",r(47,5),r(11100),"lo"],
  ["log 66600 less than 11.2",r(56,5),r(66600),"lo"],
  ["rounded log width less than 3.269",r(3269,1000),width,"lo"],
  ["log rho greater than 2.557",r(2557,1000),r(129,10),"hi"],
];
for(const [name,arg,c,side] of endpoints){
  const [lo,hi]=expBox(arg,60);
  if(side==="lo"?!gt(lo,c):!gt(c,hi))throw Error(name);
  console.log(name+" with strict 60-term directed rational enclosure");
}

const cp1=r(500001,500000), cp2=r(1000001,1000000), ellB=r(601,200);
const aPlus=r(3951,500), M67=r(67,10), M152=r(38,25);
const cp2t=D(cp2,r(750));
const extras=[
  ["root upper ratio",C(r(3),r(750),r(750),r(1,1000000)),r(1)],
  ["root inverse radius",M(cp1,S(r(1),r(1,562500))),r(1)],
  ["disk radius",r(1,749),D(cp1,r(750))],
  ["ell numerator",M(ellB,S(r(1),r(1,749))),M(r(3),cp1)],
  ["lambda threshold",r(1),cp2t],
  ["lambda numerator",M(r(4),S(r(1),cp2t)),M(r(3),cp2)],
  ["scaled lambda slack",M(S(c0,aPlus),r(13300)),M(M67,c0)],
  ["scaled lambda final",r(0),L(aPlus,r(3),M(L(r(2),S(M152,M67)),x0))],
  ["scaled main ratio",M(M152,x0),r(10)],
  ["scaled Cauchy",r(20),C(r(5),g,r(6),r(7),r(1,2))],
];
for(const [name,l,rh] of extras) {
  if(!gt(l,rh))throw Error(name);
  const [n,d]=S(l,rh),k=gcd(n,d);
  console.log(name+" strict margin "+String(n/k)+"/"+String(d/k));
}
for(const [name,arg,c] of [
  ["log 20 below 3",r(3),r(20)],
  ["log 13300 below 10",r(10),r(13300)],
  ["log x0 below 2",r(2),x0],
  ["strict upper scaled log-radius",r(1317,515),r(129,10)]
]){
  if(!gt(expBox(arg,60)[0],c))throw Error(name);
  console.log(name+" with strict 60-term directed rational enclosure");
}
