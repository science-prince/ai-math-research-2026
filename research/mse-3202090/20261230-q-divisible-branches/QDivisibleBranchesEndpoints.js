"use strict";
// Exact integer evaluation of exp endpoints with positive Taylor terms.
function assert(x,s){if(!x)throw Error(s);}
function cube(n){return n*n*n;}
function root(n){let l=0n,h=1n;while(cube(h)<=n)h*=2n;
  while(h-l>1n){const i=(l+h)/2n;if(cube(i)<=n)l=i;else h=i;}
  assert(cube(l)<=n&&n<cube(l+1n),"bracket");return l;}
function cmpExp(a,b,yNum,yDen){
  const N=230n;
  let s=1n,den=1n,z=1n;
  for(let j=1n;j<=N;j++){z*=a;s=s*b*j+z;den*=b*j;}
  const to=den*b*(N+1n),fac=b*(N+2n);
  assert(fac>a,"tail ratio");
  const uNum=s*to*(fac-a)+den*z*a*fac,uDen=den*to*(fac-a);
  if(uNum*yDen<yNum*uDen)return -1;
  if(s*yDen>yNum*den)return 1;
  throw Error("increase Taylor precision");
}


const q=88448270253n,tn=root(q*10n**18n),x=tn-500000n;
assert(tn===4455499999n,"T");
const den=10n**7n;
for(const [label,U,e] of [["negative",1499n,3n],["positive",249n,4n]]){
  const y=U*9999n*q**e;
  let a=BigInt(Math.floor(Number(x)*10*Math.log(Number(y)/Number(den))));
  while(cmpExp(a,10n*x,y,den)>0)a--;
  while(cmpExp(a+1n,10n*x,y,den)<0)a++;
  const b=a+1n;
  assert(cmpExp(a,10n*x,y,den)<0&&cmpExp(b,10n*x,y,den)>0,"strict endpoints");
  const m=a/10000000n;
  assert(b/10000000n===m,"same endpoint");
  const base=[14n,16n], last=base.map(r=>r+6n*((m-r)/6n));
  console.log([label,m,a,b,...last].join(" "));
}
