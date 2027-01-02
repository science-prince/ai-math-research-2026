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


const q=BigInt(process.argv[2]),tn=root(q*10n**18n),x=tn-500000n;
assert(q>=153448270253n&&(q-153448270253n)%5000000000n===0n,"completed-shard candidate");
for(const [name,c,e,den] of [
 ["all_signs_baseline",29n,2n,100000n],
 ["q_divides_n_negative",1499n,3n,10000000n],
 ["q_divides_n_positive",249n,4n,10000000n]]){
  const y=c*9999n*q**e;
  let a=BigInt(Math.floor(Number(x)*10*Math.log(Number(y)/Number(den))));
  while(cmpExp(a,10n*x,y,den)>0)a--;
  while(cmpExp(a+1n,10n*x,y,den)<0)a++;
  const b=a+1n;
  assert(cmpExp(a,10n*x,y,den)<0&&cmpExp(b,10n*x,y,den)>0,"strict");
  const n=a/10000000n;
  assert(b/10000000n===n,"whole floor");
  const rs=[14n,16n],cs=rs.map(r=>(n-r)/6n+1n),fin=rs.map((r,i)=>r+6n*(cs[i]-1n));
  console.log([name,n,a,b,...fin,...cs,cs[0]+cs[1]].join(" "));
}
