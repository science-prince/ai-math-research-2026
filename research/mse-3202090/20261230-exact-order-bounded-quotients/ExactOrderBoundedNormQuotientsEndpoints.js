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
const den=100000n;
const cuts=[[1,232413],[2,234219],[3,235501],[4,236495],[5,237307],[6,237994],[7,238589],[8,239114],[9,239583],[10,240008],[11,240395],[12,240752],[13,241082],[14,241389],[15,241677],[16,241947],[24,243665],[32,244902],[48,246663],[64,247922],[96,249705],[128,250975],[192,252770],[256,254046],[384,255847],[512,257125],[768,258929],[1024,260209],[2048,263295],[4096,266382],[8192,269469],[16384,272557],[32768,275645],[65536,278733]];
for(const [J,want] of cuts){
  const y=29n*BigInt(J+1)*9999n*q**2n;
  let a=BigInt(Math.floor(Number(x)*10*Math.log(Number(y)/Number(den))));
  while(cmpExp(a,10n*x,y,den)>0)a--;
  while(cmpExp(a+1n,10n*x,y,den)<0)a++;
  const b=a+1n;
  assert(cmpExp(a,10n*x,y,den)<0 && cmpExp(b,10n*x,y,den)>0,"strict endpoints");
  assert(a/10000000n===BigInt(want)&&b/10000000n===BigInt(want),"endpoint floor");
  console.log([J,want,a,b].join(" "));
}
const m=BigInt(cuts.at(-1)[1]),base=[14n,16n],cnt=base.map(r=>(m-r)/6n+1n);
const last=base.map((r,i)=>r+6n*(cnt[i]-1n));
console.log([m,...last,...cnt,cnt[0]+cnt[1]].join(" "));
