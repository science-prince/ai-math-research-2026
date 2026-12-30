"use strict";
const assert=require("node:assert/strict");
const B=[[102020,-240872,-523069,-771151,-994908,-1199637,-1388693,-1564399,-1728464,-1882205,-2026662],[918178,747604,593741,453411,324515,205553,95392,-6855,-101905,-190351,-272687],[2550494,2475981,2408506,2347417,2292180,2242352,2197554,2157464,2121799,2090311,2062782]].map(a=>a.map(BigInt));
const C0=4200000n;
const W=Array.from({length:20},(_,j)=> B.reduce((s,b)=>
  s+C0+(j%2===0?2n*b[j>>1]:b[j>>1]+b[(j>>1)+1]),0n));
const C=W.reduce((a,b)=>a+b,0n);
const ceil20=x=>(x+19n)/20n;
const D=[];
for(let r=0n;r<20n;r++){
  const E=W.reduce((s,w,j)=>
    s+w*(ceil20((BigInt(j)+1n)*r)-ceil20(BigInt(j)*r)),0n);
  D.push(20n*E-r*C);
}
const worst=D.reduce((a,b)=>a>b?a:b);
assert.equal(C,311120593n);
assert.equal(worst,83707087n);
assert.equal(D.indexOf(worst),1);
const K0=10371n;
const checks=[...Array.from({length:60},(_,i)=>K0+BigInt(i)),
  12600n,12601n,17591n,19999n,20000n,20001n];
let entries=0;
for(const k of checks){
  const freq=Array(20).fill(0n);
  for(let x=0n;x<k;x++){freq[Number(20n*x/k)]++;entries++;}
  for(let j=0;j<20;j++) assert.equal(freq[j],
    ceil20((BigInt(j)+1n)*k)-ceil20(BigInt(j)*k));
  const countSum=W.reduce((z,w,j)=>z+w*freq[j],0n);
  assert.equal(20n*countSum,k*C+D[Number(k%20n)]);
}
const positive=(label,gap)=>{assert(gap>0n,label);return gap.toString();};
const rowGap=positive("row",1971n*120000000n*K0-4000n*((C-252000000n)*K0+worst));
const capGap=positive("capacity",6n*10284n*1000n*100000n*1000n-10000n*6779n*11508n*7909n);
const KGap=positive("K minimum",2n*12600n*3257n-7909n*10370n);
const RGap=positive("R minimum",53n*3257n-8n*43n*500n);
const RCap=positive("R upper",154n*3257n-1000n*500n);
const SCap=positive("S upper",48n*12600n-600000n);
const terminal=positive("terminal (scaled 10^9)",10980589025n-10958950000n);
console.log(JSON.stringify({C:String(C),worst:String(worst),at:D.indexOf(worst),D:D.map(String),
  checkedK:checks.length,kEntries:entries,rowGap,rowGapDen:String(4000n*120000000n*K0),
  capGap,KGap,RGap,RCap,SCap,terminal}));

const V=[[135,218,269,309,344,374,402,428,452,475,496],
 [406,446,480,511,539,564,588,611,632,653,672],
 [676,702,725,748,769,790,809,828,846,863,880]];
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
function fr(n,d){assert(d>0n);const k=gcd(n,d);return [n/k,d/k];}
const plus=([a,b],[c,d])=>fr(a*d+b*c,b*d);
const mul=([a,b],[c,d])=>fr(a*c,b*d);
const negative=([a,b])=>[-a,b];
const divide=([a,b],[c,d])=>fr(a*d,b*c);
const lt=([a,b],[c,d])=>a*d<c*b;
function upperLogV(n){
  const r=fr(1000n-n,1000n+n),q=mul(r,r);
  let s=[0n,1n],term=r;
  for(let i=0n;i<42n;i++){
    s=plus(s,divide(term,[2n*i+1n,1n]));
    term=mul(term,q);
  }
  return mul([-2n,1n],s);
}
let tangentNodes=0;
for(let a=0;a<3;a++) for(let j=0;j<=10;j++){
  const d2=fr(BigInt(j),5n),v=fr(BigInt(V[a][j]),1000n);
  const t=plus(mul([1509n,500n],fr(2n*BigInt(a)+1n,2n)),divide(d2,v));
  const u=plus(mul(d2,plus(upperLogV(BigInt(V[a][j])),[-1n,1n])),
    divide(mul(t,t),fr(4n*279n,50n)));
  assert(lt(u,fr(B[a][j],1000000n)),[a,j]);
  tangentNodes++;
}
console.log(JSON.stringify({tangentNodes,method:"exact 42-term atanh lower sum for -log(v0)"}));
