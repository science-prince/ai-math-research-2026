/* Exact first-high-prime block and biased crossing replay. Node.js >=18. */
"use strict";
const start=Date.now(), cap=257;
const check=(c,s)=>{if(!c)throw new Error(s);};
const ps=[];for(let p=3;p<=cap;p+=2){
 let a=true;for(let i=3;i*i<=p;i+=2)if(p%i===0){a=false;break;}
 if(a)ps.push(p);
}
function inverse(x,p){for(let j=1;j<p;j++)if(x*j%p===1)return j;throw Error("nonunit");}
function binom(n,d){
 let y=1n;for(let j=1;j<=d;j++)y=y*BigInt(n+1-j)/BigInt(j);return y;
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
const all=[];
let directChecks=0,prefixChecks=0,derivativeChecks=0,nonzeroFixedChecks=0;
for(const d of [1,2,3,4,5,10,25,100]){
 let N=1n,D=1n;
 const rows=[];
 for(const p of ps.filter(p=>p>d)){
  const inv=Array.from({length:p},(_,j)=>j?inverse(j,p):0),pb=BigInt(p);
  const Cs=Array.from({length:p-d},(_,j)=>Number(binom(d+j,d)%pb));
  let C=0,zeroPrefix=0;const safe=[];
  for(let a=0;a<p;a++){
   // Two independent coordinates for the exact first p crossing.
   const half=d*inv[2]%p; let x=a,y=(a+half)%p;
   for(let n=1;n<p;n++){
    x=(x*(x+n+d)%p)*inv[n]%p;
    y=(y+((y*y+p*p-half*half)%p)*inv[n])%p;
   }
   check(y===(x+half)%p,"centered quadratic crossing mismatch");
   if((y*y+p*p-half*half)%p===0)C++;
   directChecks++;
   // Prefix normalization vs literal recurrence and terminal division.
   let u=a,x0=a,J=1;
   for(let n=1;n<p-d;n++){
    const k=Cs[n-1]*inv[n+d]%p;
    J=J*(1+2*k*u)%p;u=u*(1+k*u)%p;
    x0=(x0*(x0+n+d)%p)*inv[n]%p;
   }
   check(u===x0*inv[Cs.at(-1)]%p,"normalized prefix mismatch");
   if(!u){zeroPrefix++;safe.push(a);}
   if(p>d+1&&(a===0||a===p-d-1)){
    check(u===0&&J===(a===0?1:p-1),"prescribed simple prefix root");
    derivativeChecks++;
   }
   if(a===p-d){
    check(u!==0&&x0===p-d,"absorbing nonzero seed missing");nonzeroFixedChecks++;
   }
   prefixChecks++;
  }
  N*=BigInt(C);D*=pb;
  const gg=gcd(N,D);N/=gg;D/=gg;
  rows.push({p,firstCrossingAllowed:C,prefixZeroCount:zeroPrefix,firstTwoGoodPrefixResidues:safe.slice(0,2)});
 }
 let k=0;while(N*10n**BigInt(k+1)<D)k++;
 all.push({offset:d,primes:rows.length,numerator:N.toString(),denominator:D.toString(),strictPowerBound:k,rows});
}
const out={cap,offsets:all.length,directChecks,prefixChecks,derivativeChecks,nonzeroFixedChecks,all,milliseconds:Date.now()-start};
globalThis.auditLine=JSON.stringify(out,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
