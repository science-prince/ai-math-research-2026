/* Exact finite Hensel/block tests, independent of the finite field prime sieve. */
"use strict";
const started=Date.now(), check=(g,label)=>{if(!g)throw new Error(label);};
function inv(a,M){
 let b=M,x=1,y=0;
 while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}
 check(a===1,"not a unit");
 return (x%M+M)%M;
}
function binom(n,d){
 let z=1n;
 for(let i=1;i<=d;i++)z=z*BigInt(n+1-i)/BigInt(i);
 return z;
}
function test(p,d,e){
 let b=0;while(p**b<=d)b++;
 const scale=p**b,B=scale*p,mod=p**e,smaller=mod/p,eps=d%2?-1:1,n0=scale-d;
 function factors(low,high){
  const a=[];
  for(let r=low;r<high;r++){
   let unit=r,t=scale;
   while(unit%p===0){unit/=p;t/=p;}
   check(Number.isInteger(t),"p-integral scale");
   const c=Number(binom(r-1,d)%BigInt(mod));
   a.push((((eps*t*c)%mod)*inv(unit,mod)%mod+mod)%mod);
  }
  return a;
 }
 function run(a,v){
  for(const k of a)v=(v+((k*v)%mod)*v)%mod;
  return v;
 }
 function slowModP(r){
  let y=r;
  for(let k=1;k<p;k++)y=y*(y+k)%p*inv(k,p)%p;
  return y;
 }
 const pre=factors(d+1,scale), block=factors(scale,B), images=new Set();
 for(let r=0;r<mod;r++){
  const y=run(pre,r);images.add(y);
  check(y%p===r%p,"prefix coordinate changed least digit");
 }
 check(images.size===mod,"prefix not bijective");
 for(let r=0;r<p;r++)check(run(block,r)%p===slowModP(r),"block unit map depends on offset");
 const inverseDiscs=[];
 for(const residue of [0,p-1]){
  const seen=new Set();
  for(let a=0;a<smaller;a++){const y=run(block,residue+p*a);check(y%p===0,"nonzero output in root disc");seen.add(y/p);}
  check(seen.size===smaller,"root disc failed Hensel finite bijection");
  // Check the finite difference valuation, independently from surjectivity.
  function val(x){let k=0;while(x%p===0&&x){x/=p;k++;}return x?k:e;}
  for(let t=1;t<smaller;t++){
   const x=residue+p*t,z=(run(block,x)-run(block,residue)+mod)%mod;
   check(val(z)===1+val(t),"root disc failed scale valuation");
  }
  inverseDiscs.push([residue,seen.size]);
 }
 return {p,d,e,b,n0,prefixCount:images.size,blockLength:block.length,inverseDiscs};
}
const inputs=[[2,0,5],[2,2,5],[3,0,4],[3,4,4],[5,0,3],[5,7,3],[7,3,3],[11,11,3],[13,2,3]];
const out={tests:inputs.map(x=>test(...x)),milliseconds:Date.now()-started};
globalThis.auditLine=JSON.stringify(out,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
