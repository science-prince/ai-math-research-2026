"use strict";
const {createHash}=require("crypto");
const begin=performance.now();
const allPeriod=6983776800;
function primes(n){
  const sieve=new Uint8Array(n+1), out=[];
  for(let p=2;p<=n;p++)if(!sieve[p]){
    out.push(p);
    if(p*p<=n)for(let j=p*p;j<=n;j+=p)sieve[j]=1;
  }
  return out;
}
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function powBySquares(a,n,l){let r=1;for(;n;n=Math.floor(n/2),a=a*a%l)if(n%2)r=r*a%l;return r;}
const periods=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,allPeriod];
const groups=periods.map(()=>[]);
for(const p of primes(5000)){
  const f=p-1,k=periods.findIndex(t=>t%f===0);
  if(p<5||k<0)continue;
  const limb=new Uint8Array(p);
  for(let x=0;x<p;x++)limb[(x-1)*x*(x+1)%p]=1;
  const bits=p<=1200 ? new Uint8Array(p*f):null;
  if(bits) for(let a=0;a<p;a++){
    let w=a===0?0:1;
    for(let j=0;j<f;j++,w=w*a%p) bits[a*f+j]=limb[(w+p-a)%p];
  }
  groups[k].push({p,f,limb,bits});
}
const avoid=groups.flat().filter(o=>o.p<=197&&o.limb[2]===0).map(o=>o.p);
let cur=[], next=[];
function survives(q){
  cur.length=2;cur[0]=2;cur[1]=4;
  let low=6;
  for(let k=0;k<periods.length;k++){
    const high=periods[k], choices=high/low, stage=groups[k];
    next.length=0;
    for(let ii=0;ii<cur.length;ii++) for(let j=0,e=cur[ii];j<choices;j++,e+=low){
      let ok=true;
      for(let h=0;h<stage.length;h++){
        const {p,f,limb,bits}=stage[h], a=q%p, ex=e%f;
        if(a===0) continue; // q=ell: avoid an exponent-zero residue lift for base zero.
        if(!(bits?bits[a*f+ex]:limb[(powBySquares(a,ex,p)+p-a)%p])){
          ok=false;break;
        }
      }
      if(ok)next.push(e);
    }
    if(!next.length)return false;
    const tmp=cur;cur=next;next=tmp;
    low=high;
  }
  return true;
}
const lo=Number(process.argv[2]),hi=Number(process.argv[3]);
if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<25||lo>=hi||hi>1000000001)
  throw Error("bad interval");
const start=lo+(25-lo%24)%24,N=Math.max(0,Math.ceil((hi-start)/24));
const ps=primes(Math.floor(Math.sqrt(hi-1))).slice(2), B=1000000, rows=[];
for(let i=0;i<N;i+=B){
  const b=start+24*i,n=Math.min(B,N-i), last=b+24*(n-1), composite=new Uint8Array(n);
  for(const p of ps){
    if(p*p>last)break;
    let v=Math.max(p,Math.ceil(b/p));
    while((v*p)%24!==1)v++;
    for(let j=(v*p-b)/24;j<n;j+=p)composite[j]=1;
  }
  let count=0,pre=0,unres=0;
  for(let j=0;j<n;j++)if(!composite[j]){
    const q=b+24*j;
    count++;
    if(avoid.some(p=>(q+1)%p===0))continue;
    pre++;
    if(survives(q)){
      unres++; process.stdout.write(`UNRESOLVED ${q}\n`);
    }
  }
  rows.push([b,n,count,pre,unres]);
}
const digest=createHash("sha256").update(JSON.stringify(rows)).digest("hex");
const total=[0,0,0,0];
for(const r of rows)for(let j=0;j<4;j++)total[j]+=r[j+1];
console.log(JSON.stringify({lo,hi,nBlocks:rows.length,total,digest,wall_s:(performance.now()-begin)/1000}));
if(total[3]!==0)process.exitCode=1;
