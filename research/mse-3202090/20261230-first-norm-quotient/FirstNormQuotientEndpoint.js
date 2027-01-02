"use strict";
const c=require("node:crypto");
function assert(x,s){if(!x)throw Error(s);}
function cube(n){return n*n*n;}
function root(n){let l=0n,h=1n;while(cube(h)<=n)h*=2n;
  while(h-l>1n){const i=(l+h)/2n;if(cube(i)<=n)l=i;else h=i;}
  assert(cube(l)<=n&&n<cube(l+1n),"bracket");return l;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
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


const q=88448270253n,tn=root(q*10n**18n),x=tn-500000n,y=29n*9999n*q**2n,yn=50000n;
const a=2324134532254n,b=a+1n;
assert(tn===4455499999n&&cmpExp(a,10n*x,y,yn)<0&&cmpExp(b,10n*x,y,yn)>0,"strict interval");
const N=a/10000000n,L=[14n,16n], cnt=L.map(t=>(N-t)/6n+1n), ends=cnt.map((c,i)=>L[i]+6n*(c-1n));
console.log([a,b,...ends,...cnt,cnt[0]+cnt[1]].join(" "));
