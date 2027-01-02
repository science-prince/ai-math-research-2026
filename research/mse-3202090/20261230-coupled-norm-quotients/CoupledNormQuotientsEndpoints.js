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


const cuts=[[65536,278733],[131072,281821],[262144,284908],[524288,287996],[1048576,291084],[2097152,294172],[4194304,297260],[8388608,300348]];
const q=88448270253n,tn=root(q*10n**18n),x=tn-500000n;
assert(tn===4455499999n,"T");
const den=100000n;
function ceil(px,qx){return (px+qx-1n)/qx;}
for(const [jc,mc] of cuts){
 const J=BigInt(jc),m=BigInt(mc),y=29n*(J+1n)*9999n*q**2n;
 let a=BigInt(Math.floor(Number(x)*10*Math.log(Number(y)/Number(den))));
 while(cmpExp(a,10n*x,y,den)>0)a--;
 while(cmpExp(a+1n,10n*x,y,den)<0)a++;
 const b=a+1n;
 assert(cmpExp(a,10n*x,y,den)<0 && cmpExp(b,10n*x,y,den)>0,"strict endpoints");
 assert(a/10000000n===m&&b/10000000n===m,"same floor");
 let s=1n;
 while(5n*s*s<116n*(J+1n))s*=2n;
 let l=s/2n;
 while(s-l>1n){const t=(s+l)/2n;if(5n*t*t<116n*(J+1n))l=t;else s=t;}
 assert(5n*l*l<116n*(J+1n)&&5n*s*s>=116n*(J+1n),"s bracket");
 const K=s+ceil(58n*(J+1n),50n*4455n)+ceil(J+m*m+m+5n,q)+1n;
 console.log([J,m,a,b,K].join(" "));
}
const m=BigInt(cuts.at(-1)[1]),base=[14n,16n],cnt=base.map(r=>(m-r)/6n+1n);
const last=base.map((r,i)=>r+6n*(cnt[i]-1n));
console.log([m,...last,...cnt,cnt[0]+cnt[1]].join(" "));
