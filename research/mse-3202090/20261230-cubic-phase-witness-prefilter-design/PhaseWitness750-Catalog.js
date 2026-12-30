
"use strict";
// Bounded performance comparison in two duplicate, already covered slices.
const assert=require("node:assert/strict");
const P=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,6983776800];
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function factors(d){const ps=[];for(let p=2;p*p<=d;p++)if(d%p===0){ps.push(p);while(d%p===0)d/=p;}if(d>1)ps.push(d);return ps;}
function primeList(n){const bits=new Uint8Array(n+1),a=[];for(let p=2;p<=n;p++)if(!bits[p]){a.push(p);if(p*p<=n)for(let i=p*p;i<=n;i+=p)bits[i]=1;}return a;}
const groups=P.map(()=>[]),im=new Map(),fs=new Map(),pref=[];
for(const l of primeList(5000))if(l>=5){
 const k=P.findIndex(d=>d%(l-1)===0);if(k<0)continue;
 const a=new Uint8Array(l);for(let i=0;i<l;i++)a[i*(i-1)*(i+1)%l]=1;
 groups[k].push(l);im.set(l,a);fs.set(l,factors(l-1));if(l<=197&&!a[2])pref.push(l);
}
function pow(x,n,l){let b=1;while(n){if(n%2)b=b*x%l;x=x*x%l;n=Math.floor(n/2);}return b;}

const Es=Array.from({length:120},(_,e)=>e).filter(e=>e%6===2||e%6===4);
let mods=0,residues=0,probed=0,total=[0,0,0,0],largestEntry=0,nWithAny=0,bitmapBits=0,tables=0,assuredPatterns=0,touched=0;
let byWitness=[]; const res=[];
for(const l of groups.flat()){
 mods++;residues+=l;bitmapBits+=Es.length*l;
 const bins=[0,0,0,0],image=im.get(l);
 const counts=new Uint32Array(Es.length);
 for(let a=1;a<l;a++){
   const base=pow(a,120,l),br=[false,base===1,base*base%l===1,base*base%l*base%l===1];
   if(!br[1]&&!br[2]&&!br[3])continue;
   assuredPatterns++;
   for(let k=0;k<Es.length;k++){
     const e=Es[k]; const x=pow(a,e,l);let h=0;
     if(br[1]&&!image[(x+l-a)%l])h=1;
     if(!h&&br[2]&&!image[(x+l-a)%l]&&!image[(x*base%l+l-a)%l])h=2;
     if(!h&&br[3]&&!image[(x+l-a)%l]&&!image[(x*base%l+l-a)%l]&&!image[(x*base%l*base%l+l-a)%l])h=3;
     if(h){
       assert.equal(pow(a,120*h,l),1);
       assert.ok(Array.from({length:h},(_,j)=>!image[(pow(a,e+120*j,l)+l-a)%l]).every(Boolean));
       bins[h]++;counts[k]++;
     }
   }
 }
 const T=bins[1]+bins[2]+bins[3]; if(T>0)nWithAny++;
 for(let h=1;h<=3;h++)total[h]+=bins[h];
 largestEntry=Math.max(largestEntry,T);
 tables+=counts.filter(n=>n>0).length;
 if(T)byWitness.push([l,T,bins.slice(1)]);
}
byWitness.sort((a,b)=>b[1]-a[1]);
console.log(JSON.stringify({mods,residues,classes:Es.length,eligibleModuliWithAnyRejection:nWithAny,nonemptyTables:tables,
 residuePairsEligibleForAnOrderTest:assuredPatterns,rejectionEntriesByH:total.slice(1),rawDenseTableBits:bitmapBits,largestEntriesAtOneModulus:largestEntry,
 numberOfChecksForAllRejections:total.reduce((s,n,h)=>s+h*n,0),largestWitnessCatalog:byWitness.slice(0,8)}));
