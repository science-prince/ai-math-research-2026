'use strict';
const assert = require("node:assert/strict");
const limit=Number(process.argv[2]||1000000);
const Qmax=limit+1024;
assert(limit>=200&&Qmax<2**26);
const sieve=new Uint8Array(Qmax+1);
for(let i=2;i*i<=Qmax;i++)if(!sieve[i])for(let j=i*i;j<=Qmax;j+=i)sieve[j]=1;
const P=[];
for(let i=2;i<=Qmax;i++)if(!sieve[i])P.push(i);
let n=1;while(n<P.length)n*=2;
const tree=Array(2*n).fill(1n), D=Array(P.length);
for(let i=0;i<P.length;i++)tree[n+i]=BigInt(P[i]);
for(let i=n-1;i>=1;i--)tree[i]=tree[2*i]*tree[2*i+1];
function rem(i,x){
  if(i>=n){if(i-n<P.length)D[i-n]=Number(x);return;}
  let a=tree[2*i],b=tree[2*i+1];
  rem(2*i,x%a);rem(2*i+1,(x%b)*(a%b)%b);
}
rem(1,1n);
function mod(a,p){let x=a%p;return x<0?x+p:x}
function inv(a,p){let x=0,y=1,b=p;
 while(a){let k=Math.floor(b/a);[b,a]=[a,b-k*a];[x,y]=[y,x-k*y];}
 assert.equal(b,1);
 return mod(x,p);
}
const invD=P.map((q,i)=>inv(D[i],q));
function DPInvAt(i,t){
 const q=P[t];
 let R=invD[t];
 for(let k=i;k<t;k++)R=(R*P[k])%q;
 return R;
}
function allBad(i,t){
 const p=P[i],q=P[t],r=(p*DPInvAt(i,t))%q;
 const S=new Set();
 for(let s=1;s<=q-p;s++){
  const j=(r*inv(s,q))%q;
  if(j>0&&j<p)S.add(j);
 }
 return S;
}
// Independent direct modular prefixes: many dense small tests and 64 dispersed checks.
let qchecks=0;
const checkAt=new Set(Array.from({length:Math.min(P.length,1200)},(_,i)=>i));
for(let t=0;t<64;t++)checkAt.add(Math.floor(t*(P.length-1)/63));
for(const t of checkAt){
 const q=P[t];let a=1;
 for(let k=0;k<t;k++)a=a*P[k]%q;
 assert.equal(D[t],a);qchecks++;
}
// Distinct implementation: reconstruct D_p directly in field and test all multipliers for small p.
let directRows=0,directHits=0,trials=0,firstCandidates=0, totalRemoved=0;
let byNeed={}, failures=[], maxPrimeOffsets=0, maxOffset={p:0,delta:0}, depthExamples=[];
let pairs=0, maxSurvive=0, allDirectOracle=0;
let countTwo={}, pairKinds={}, categories=[], badTriples=[], firstFreed=0, wrapCases=0;
for(let i=0;i<P.length-8;i++){
 let p=P[i];if(p<=199)continue;if(p>limit)break;
 pairs+=p-1;
 let B=allBad(i,i+1), first=B.size, t=i+1;
 firstCandidates+=first;maxSurvive=Math.max(maxSurvive,first);
 firstFreed+=P[t]-p-first;
 if((P[t]-p)**2>=P[t])wrapCases++;
 if(p<=1300){
  let q=P[t],a=1;
  for(let k=0;k<i;k++)a=(a*P[k])%q;
  for(let j=1;j<p;j++){
   let miss=false;
   for(let s=1;s<=q-p;s++)if((s*a*j)%q===p)miss=true;
   assert.equal(B.has(j),miss);allDirectOracle++;
  }
 }
 let lastkill;
 assert(p+2<=P[t]&&P[t]<2*p);
 while(B.size>0&&t+1<P.length&&t<i+8){
  ++t;const q=P[t],b=(p*DPInvAt(i,t))%q;
  assert(q<2*p);
  for(const j of B){
   const s=b*inv(j,q)%q;
   if(s>q-p){
      // The represented complementary index is in the unique range (q-p,q).
      assert(s<q);
      B.delete(j);lastkill={j,q,s};totalRemoved++;
   }
  }
  if(t===i+2){
   countTwo[B.size]=(countTwo[B.size]||0)+1;
   if(B.size>=2){
    const list=[...B].sort((x,y)=>x-y),q0=P[i+1],r0=q0-p,q1=P[i+2],r1=q1-p;
    const rows=list.map(j=>({j,s0:p*DPInvAt(i,i+1)%q0*inv(j,q0)%q0,s1:p*DPInvAt(i,i+2)%q1*inv(j,q1)%q1}));
    let prop=0,trans=0;
    for(let a=0;a<rows.length;a++)for(let b=a+1;b<rows.length;b++){
      const A=rows[a],B=rows[b];
      if(A.s0*B.s1===A.s1*B.s0){
        prop++;
        if(q0*q1>p*(r0+r1)){assert.equal(A.j*A.s0,B.j*B.s0);assert.equal(A.j*A.s1,B.j*B.s1);}
      }else trans++;
    }
    const kind=prop&&trans?'mixed':prop?'proportional':'transverse';
    pairKinds[kind]=(pairKinds[kind]||0)+1;
    categories.push({p,q0,q1,n:rows.length,kind,rows});
   }
  }
 }
 if(B.size){failures.push({p,bad:[...B]});continue;}
 byNeed[t-i]=(byNeed[t-i]||0)+1;trials++;
 if(t-i>=3)depthExamples.push({p,first,need:t-i,q:P[t],j:lastkill?.j});
 if(t-i>maxPrimeOffsets)maxPrimeOffsets=t-i;
 if(P[t]-p>maxOffset.delta)maxOffset={p,q:P[t],delta:P[t]-p};
}
assert.equal(failures.length,0);
console.log(JSON.stringify({limit,primes:P.length,pairs,qchecks,allDirectOracle,trials,firstCandidates,totalRemoved,byNeed,maxPrimeOffsets,maxOffset,maxSurvive,depthExamples:depthExamples.slice(0,15),depthCount:depthExamples.length,tailDepthExamples:depthExamples.slice(-2),countTwo,pairKinds,categories,firstFreed,wrapCases,failures}))
