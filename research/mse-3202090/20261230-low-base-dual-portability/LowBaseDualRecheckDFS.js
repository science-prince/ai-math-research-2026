"use strict";
const {createHash} = require("node:crypto");
const t0=performance.now();
const L=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,6983776800];
function primeList(n){
  const a=new Uint8Array(n+1), out=[];
  for(let p=2;p<=n;p++) if(!a[p]){
    out.push(p);
    if(p*p<=n) for(let j=p*p;j<=n;j+=p) a[j]=1;
  }
  return out;
}
function powmod(a,t,l){
  let v=1;
  while(t){
    if(t%2===1) v=v*a%l;
    a=a*a%l;
    t=Math.floor(t/2);
  }
  return v;
}
const tests=L.map(()=>[]);
const global=[];
for(const l of primeList(5000)){
  if(l<5) continue;
  const k=L.findIndex(t=>t%(l-1)===0);
  if(k<0)continue;
  const image=new Uint8Array(l);
  for(let i=0;i<l;i++) image[(i*(i-1)*(i+1)+l)%l]=1;
  let a=null;
  if(l<=750){
    a=new Uint8Array(l*(l-1));
    for(let r=0;r<l;r++){
      let v=1;
      const b=r*(l-1);
      for(let j=0;j<l-1;j++){
        v=v*r%l;
        a[b+j]=image[(v+l-r)%l];
      }
    }
  }
  if(l<=197 && image[2%l]===0) global.push(l);
  tests[k].push({l,image,a});
}
for(let k=1;k<L.length;k++) if(L[k]%L[k-1]!==0) throw new Error("bad nesting");
function possible(q, k, e){
  if(k===L.length) return e;
  const period=k===0?6:L[k-1], cap=L[k];
  for(;e<=cap;e+=period){
    let ok=true;
    for(const {l,image,a} of tests[k]){
      const r=q%l,u=(e-1)%(l-1);
      if(r===0) continue; // q=ell: q^m-q is zero for every positive m.
      if(!(a ? a[r*(l-1)+u] : image[(powmod(r,u+1,l)+l-r)%l])){
        ok=false;
        break;
      }
    }
    if(ok){
      const v=possible(q,k+1,e);
      if(v!==0) return v;
    }
  }
  return 0;
}
function assert(c,s){if(!c)throw new Error(s);}
const lo=Number(process.argv[2]), hi=Number(process.argv[3]);
assert(Number.isSafeInteger(lo) && Number.isSafeInteger(hi) && 25<=lo && lo<hi && hi<=1000000001,
       "expected exact half-open interval 25 <= lo < hi <= 10^9+1");
const first=lo+(25-lo%24)%24;
const n=Math.max(0,Math.ceil((hi-first)/24));
const sieveBases=primeList(Math.ceil(Math.sqrt(hi))).filter(p=>p>=5).map(p=>{
  for(let t=1;t<24;t++) if((t*p+1)%24===0){
    const v=(t*p+1)/24;
    assert(24*v%p===1, "bad inverse");
    return [p,v];
  }
  throw new Error("no inverse");
});
const block=1000000, blocks=[];
for(let i0=0;i0<n;i0+=block){
  const len=Math.min(block,n-i0), b=first+24*i0, bits=new Uint8Array(len);
  for(const [p,v] of sieveBases){
    const j0=Math.max(0,Math.ceil((p*p-b)/24));
    if(j0>=len)continue;
    const residue=(p-(b%p)*v%p)%p;
    const j=j0+(residue+p-j0%p)%p;
    for(let k=j;k<len;k+=p)bits[k]=1;
  }
  let primes=0,afterGlobal=0,open=0;
  for(let i=0;i<len;i++) if(bits[i]===0){
    const q=b+24*i;
    primes++;
    if(global.some(p=>(q+1)%p===0))continue;
    afterGlobal++;
    const e=possible(q,0,2)||possible(q,0,4);
    if(e){
      open++;
      process.stdout.write(`UNRESOLVED q=${q} e=${e} modulus=${L.at(-1)}\n`);
    }
  }
  const rec=[b,len,primes,afterGlobal,open];
  blocks.push(rec);
}
const totals=[n,0,0,0];
for(const a of blocks) for(let j=1;j<4;j++) totals[j]+=a[j+1];
const digest=createHash("sha256").update(JSON.stringify(blocks)).digest("hex");
process.stdout.write(JSON.stringify({lo,hi,nBlocks:blocks.length,totals,tests:tests.map(x=>x.length),global,digest,wall_s:(performance.now()-t0)/1000,blocks})+"\n");
if(totals[3]) process.exitCode=1;
