/* Exact weighted first-escape sieve for zero offset; Node.js >=18. */
"use strict";
const start=Date.now(),CAP=10000;
const check=(v,s)=>{if(!v)throw new Error(s);};
function primes(cap){
 const F=new Uint8Array(cap+1),a=[];
 for(let p=2;p<=cap;p++)if(!F[p]){if(p>2)a.push(p);for(let n=p*p;n<=cap;n+=p)F[n]=1;}
 return a;
}
function pow(a,k,p){let r=1;while(k){if(k&1)r=r*a%p;a=a*a%p;k>>=1;}return r;}
function direct(p){
 const inv=new Int32Array(p);inv[1]=1;
 for(let i=2;i<p;i++)inv[i]=(p-Math.floor(p/i)*inv[p%i]%p)%p;
 let I=Array.from({length:p},(_,x)=>x),C=new Int32Array(p).fill(1),D=new Int32Array(p);
 for(let k=1;k<p;k++){
  const B=[];
  for(const x of I){
   const z=(x*(x+k)%p)*inv[k]%p;
   if(!D[z])B.push(z);D[z]+=C[x];C[x]=0;
  }
  I=B;[C,D]=[D,C];
 }
 function single(x){
  for(let k=1;k<p;k++)x=(x*(x+k)%p)*inv[k]%p;
  return x;
 }
 return {distribution:I.sort((a,b)=>a-b).map(x=>[x,C[x]]),single};
}
function normalized(p){
 const fac=new Int32Array(p),iv=new Int32Array(p);fac[0]=1;
 for(let i=1;i<p;i++)fac[i]=i*fac[i-1]%p;
 let z=pow(fac[p-1],p-2,p);
 for(let i=p-1;i>=1;i--){iv[i]=z*fac[i-1]%p;z=z*i%p;}
 let M=new Map(Array.from({length:p},(_,y)=>[y,1]));
 for(let k=1;k<p;k++){
  const K=k===p-1?p-1:k*iv[k+1]%p, Q=new Map(), S=new Map();
  for(const [y,c] of M){const r=Math.min(y,p-1-y);Q.set(r,(Q.get(r)||0)+c);}
  for(const [y,c] of Q){const u=((y*(y+1)%p)*K)%p;S.set(u,(S.get(u)||0)+c);}
  M=S;
 }
 function single(x){
  for(let k=1;k<p;k++){const K=k===p-1?p-1:k*iv[k+1]%p;x=((x*(x+1)%p)*K)%p;}
  return x;
 }
 return {distribution:[...M].sort((a,b)=>a[0]-b[0]),single};
}
function atoms(p,data){
 const F=new Map(), table=[];
 for(const [x,c] of data.distribution){
  let r=x*x%p,L=0;
  const visited=new Set();
  while(r&&!visited.has(r)){
   visited.add(r);L++;
   if(!F.has(r)){const z=data.single(r);F.set(r,z*z%p);}
   r=F.get(r);
  }
  table.push([x,c,r===0?L:"infinite"]);
 }
 return table;
}
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const summary=[];
let num=1n,den=1n,positive=0; const P=primes(CAP);
for(const p of P){
 const a=atoms(p,direct(p)),b=atoms(p,normalized(p));
 check(JSON.stringify(a)===JSON.stringify(b),"atom counts/lengths differ at "+p);
 check(a.reduce((s,r)=>s+r[1],0)===p,"missing weights "+p);
 const L=Math.max(...a.map(r=>r[2]==="infinite"?0:r[2]));
 const K=BigInt(p)**BigInt(L),V=BigInt(p-1)*K;
 let D=0n;
 for(const [x,c,l] of a)D+=BigInt(c)*(K-(l==="infinite"?0n:BigInt(p)**BigInt(L-l)));
 check(D>=0n&&D<=V,"bad probability");
 if(D)positive++;
 const g=gcd(D,V);
 num*=V-D;den*=V;
 const z=gcd(num,den);num/=z;den/=z;
 summary.push({p,atoms:a,exclusionProbability:[(D/g).toString(),(V/g).toString()]});
}
let k=Math.max(0,den.toString().length-num.toString().length-1);
while(num*10n**BigInt(k+1)<den)k++;
check(num*10n**BigInt(k)<den,"invalid bound");
const out={cap:CAP,primes:P.length,positiveExclusion:positive,strictPowerBound:k,
           survivorNumerator:num.toString(),survivorDenominator:den.toString(),
           primeRows:summary,milliseconds:Date.now()-start};
globalThis.auditLine=JSON.stringify(out,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
