/* Node.js >=18. Exact ordinary-rational p-adic first-failure replay. */
"use strict";
const started=Date.now(), assert=(v,s)=>{if(!v)throw new Error(s);};
function inverse(a,m){
 let b=m,x=1n,y=0n;
 while(b){const q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y];}
 assert(a===1n,"nonunit part of denominator");
 return (x%m+m)%m;
}
function phi(a,delta,p){
 for(let k=1;k<p;k++)a=Number(BigInt(a*(a+k+delta))*inverse(BigInt(k),BigInt(p))%BigInt(p));
 return a;
}
function phiCheck(a,delta,p){
 // Independent small-field oracle: unique preimage of multiplication by k.
 for(let k=1;k<p;k++){
  const t=a*(a+k+delta)%p;let e=0;
  while(k*e%p!==t)e++;
  a=e;
 }
 return a;
}
function finiteMap(p,delta){
 const A=Array.from({length:p},(_,x)=>{
  const a=phi(x,delta,p),b=phiCheck(x,delta,p);
  assert(a===b,"finite field map disagrees");return a;
 });
 return A;
}
function simulate(p,s,A,delta,modShiftC=0,modShiftD=0,zeroOffset=false){
 const t=p**s, q=BigInt(p), c1=BigInt(t*(A+p*modShiftC)),d=zeroOffset?0n:BigInt(t*(delta+p*modShiftD));
 assert(c1>0n,"nonpositive seed");
 const h=finiteMap(p,0), biased=finiteMap(p,delta);
 const units=[], b=biased[A];
 assert(b!==0&&(b+delta)%p!==0,"wrong first block witness");
 units.push(b);
 let x=b*(b+delta)%p;
 for(let i=1;i<=s;i++){
  const y=h[x];assert(y!==0,"descent stops before claimed failure");
  units.push(y);x=y*y%p;
 }
 const stop=(p**(s+2)-p)/(p-1);
 let vk=3;for(let z=stop;z>=p;){z=Math.floor(z/p);vk+=z;}
 let M=q**BigInt(vk),c=c1%M,hit=0;
 const obs=[];
 for(let i=0,n0=0;i<=s;i++){n0+=p**(s+1-i);obs.push(n0);}
 const before=[];
 for(let n=1;n<=stop;n++){
  let u=n,r=1n;
  while(u%p===0){u/=p;r*=q;}
  const K=BigInt(n);
  const product=(c*((c+K+d)%M))%M;
  if(obs.includes(n)){
   const i=obs.indexOf(n),v=p**(s-i),res=Number(c/BigInt(v)%q);
   assert(c%BigInt(v)===0n&&res===units[i],"exact trajectory does not match boundary residue");
   before.push([n,s-i,res]);
  }
  if(product%r){hit=n;break;}
  M/=r;
  c=product/r*inverse(BigInt(u),M)%M;
 }
 assert(hit===stop,"wrong first p-obstruction: got "+hit+" instead of "+stop);
 return {p,s,c1:c1.toString(),d:d.toString(),firstUpdate:hit,firstTerm:hit+1,before};
}
const results=[];
for(let s=0;s<=4;s++){
 results.push(simulate(7,s,2,0,s,0,true));
 results.push(simulate(7,s,4,0,1,3));
 results.push(simulate(7,s,5,3,1,2));
 results.push(simulate(7,s,1,4,2,1));
}
for(let s=0;s<=3;s++){
 results.push(simulate(11,s,1,0,0,0,true));
 results.push(simulate(11,s,9,0,1,2));
}
for(let s=0;s<=2;s++){
 results.push(simulate(19,s,2,2,2,1));
 results.push(simulate(3,s,1,0,1,2));
}
const summaries=[3,7,11,19].map(p=>{
 const A=finiteMap(p,0);
 return {p,originPhi:p<=11?A:undefined,range:[...new Set(A)].sort((a,b)=>a-b)};
});
const out={cases:results.length,largestFirstUpdate:Math.max(...results.map(r=>r.firstUpdate)),summaries,results,milliseconds:Date.now()-started};
globalThis.auditLine=JSON.stringify(out,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
