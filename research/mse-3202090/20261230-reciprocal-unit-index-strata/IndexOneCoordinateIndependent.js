"use strict";
const c=require("node:crypto");
function assert(x,s){if(!x)throw Error(s);}
function cube(n){return n*n*n;}
function root(n){let l=0n,h=1n;while(cube(h)<=n)h*=2n;
  while(h-l>1n){const i=(l+h)/2n;if(cube(i)<=n)l=i;else h=i;}
  assert(cube(l)<=n&&n<cube(l+1n),"bracket");return l;}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function cmpExp(a,b,yNum,yDen){
  const N=170n;
  let s=1n,den=1n,z=1n;
  for(let j=1n;j<=N;j++){z*=a;s=s*b*j+z;den*=b*j;}
  const to=den*b*(N+1n),fac=b*(N+2n);
  assert(fac>a,"tail ratio");
  const uNum=s*to*(fac-a)+den*z*a*fac,uDen=den*to*(fac-a);
  if(uNum*yDen<yNum*uDen)return -1;
  if(s*yDen>yNum*den)return 1;
  throw Error("increase Taylor precision");
}

const q=88448270253n,tn=root(q*10n**18n), x=tn-500000n;
assert(tn===4455499999n,"T");
const rows=[];
for(const jj of [0n,1n,11n,13n,23n,37n]){
 let y=5n*9999n*q,den=10000n;
 if(jj){
   const a=2n*tn**4n,b=10n**24n*jj*jj;
   if(a*den>y*b){y=a;den=b;}
 }
 let lo=BigInt(Math.floor(Number(x)*10*Math.log(Number(y)/Number(den))));
 while(cmpExp(lo,10n*x,y,den)>0)lo--;
 while(cmpExp(lo+1n,10n*x,y,den)<0)lo++;
 const hi=lo+1n;
 assert(cmpExp(lo,10n*x,y,den)<0&&cmpExp(hi,10n*x,y,den)>0,"strict interval");
 const n=lo/10000000n;assert(hi/10000000n===n,"whole endpoint");
 const L=[14n,16n],cnt=L.map(v=>(n-v)/6n+1n);
 const ends=L.map((v,i)=>v+6n*(cnt[i]-1n));
 const row=[jj,n,...ends,...cnt,cnt[0]+cnt[1],lo,hi].map(Number);
 assert(row.every(Number.isSafeInteger),"row precision");
 rows.push(row);console.log(row.join(" "));
}
console.log("rows SHA-256",c.createHash("sha256").update(JSON.stringify(rows)).digest("hex"));
