/* Exact signed factor cutoff certificate, two independent routes; Node.js >=18. */
"use strict";
const started=Date.now(), need=(x,s)=>{if(!x)throw new Error(s);};
function slots(n,oddOnly){
 if(oddOnly)return n%2;
 let r=1;while((n&1)===0){n>>=1;r++;}return r;
}
function byProducts(N,oddOnly){
 const C=Array(N+1).fill(0n),Q=new Int8Array(N+1),counts=Array(N+1).fill(0),empty=Array(N+1).fill(0);
 C[0]=1n;counts[0]=1;let deepest=0,example=null,visits=0;
 const push=(k,sign)=>{for(let j=N;j>=k;j--)C[j]+=sign*C[j-k];};
 const pop=(k,sign)=>{for(let j=k;j<=N;j++)C[j]-=sign*C[j-k];};
 function go(k){
   if(k>N)return;
   visits++;
   const r=slots(k,oddOnly);
   for(let q=0;q<=r;q++){
     const v=C[k]+BigInt(2*q-r);
     if(v < -1n || v > 1n || (k===1&&v!==1n))continue;
     counts[k]++;
     Q[k]=q;
     if(k>deepest){deepest=k;example=Array.from(Q.slice(1,k+1));}
     for(let t=0;t<q;t++)push(k,1n);
     for(let t=q;t<r;t++)push(k,-1n);
     need(C[k]===v,"nonlinear own coefficient");
     go(k+1);
     for(let t=q;t<r;t++)pop(k,-1n);
     for(let t=0;t<q;t++)pop(k,1n);
   }
 }
 go(1);
 return {counts,deepest,example,visits};
}
function byLogDerivative(N,oddOnly){
 const A=Array(N+1).fill(0n), L=Array(N+1).fill(0n), Q=new Int8Array(N+1), counts=Array(N+1).fill(0);
 A[0]=1n;counts[0]=1;let deepest=0,example=null,visits=0;
 function go(k){
   if(k>N)return;
   visits++;
   const r=slots(k,oddOnly),kk=BigInt(k);
   let b=0n,u=0n;
   for(let n=1;n<k;n++){
     if(k%n===0)b+=BigInt(n*((k/n)%2?2*Q[n]-slots(n,oddOnly):-slots(n,oddOnly)));
     u+=L[n]*A[k-n];
   }
   for(let q=0;q<=r;q++){
     const Lk=b+kk*BigInt(2*q-r);
     const numerator=u+Lk;
     need(numerator%kk===0n,"log recurrence must be integral");
     const v=numerator/kk;
     if(v < -1n || v > 1n || (k===1&&v!==1n))continue;
     counts[k]++;
     A[k]=v;L[k]=Lk;Q[k]=q;
     if(k>deepest){deepest=k;example=Array.from(Q.slice(1,k+1));}
     go(k+1);
   }
 }
 go(1);
 return {counts,deepest,example,visits};
}
function reconstructBinary(Q){
 const n=Q.length, aggregate=Array(n+1).fill(0n);
 aggregate[0]=1n;
 for(let k=1;k<=n;k++){
   const r=slots(k,false),q=Q[k-1];
   for(let j=0;j<r;j++)for(let l=n;l>=k;l--)aggregate[l]+=(j<q?1n:-1n)*aggregate[l-k];
 }
 const reasoned=Array(n+1).fill(0n);reasoned[0]=1n;
 const actualFactors=[];
 for(let k=1;k<=n;k++){
   const signs=[1n], tags=[];
   for(let j=0;k*2**j<=n;j++)tags.push(j<Q[k*2**j-1]);
   for(let m=1;k*m<=n;m++){
     let v=1n;
     for(let j=0;m>>j;j++)if((m>>j)&1)v*=tags[j]?1n:-1n;
     signs.push(v);
   }
   const P=Array(n+1).fill(0n);
   for(let i=0;i<=n;i++)if(reasoned[i])for(let m=0;m<signs.length&&i+k*m<=n;m++)P[i+k*m]+=reasoned[i]*signs[m];
   for(let i=0;i<=n;i++)reasoned[i]=P[i];
   actualFactors.push({k,plusBits:tags.map((t,j)=>t?j:null).filter(x=>x!==null)});
 }
 need(aggregate.every((v,i)=>v===reasoned[i]&&v>=-1n&&v<=1n),"original-factor reconstruction");
 return {coefficients:aggregate.map(Number),actualFactors};
}
const cases=[];
for(const [N,special] of [[28,true],[76,false]]){
 const a=byProducts(N,special),b=byLogDerivative(N,special);
 need(JSON.stringify(a)===JSON.stringify(b),"independent searches disagree");
 need(a.deepest===N-1&&a.counts[N]===0,"unexpected cutoff");
 cases.push({family:special?"odd parts only":"all binary digit-multiplicative signs",N,...a});
}
const out={cases,binaryReconstruction:reconstructBinary(cases[1].example),milliseconds:Date.now()-started};
globalThis.auditLine=JSON.stringify(out,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
