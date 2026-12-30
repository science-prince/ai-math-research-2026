#!/usr/bin/env node
"use strict";
const crypto=require("node:crypto");
const sort=x=>x.sort((a,b)=>a<b?-1:a>b?1:0), key=x=>x.join(",");
function cases(){
 const map=new Map();function add(a,w,r){map.set(key([a,w,r]),[a,w,r]);}
 for(let a=2n;a<=10n;a++)for(let w=2n;w<=20n;w++)for(let r=0;r<=8;r++)add(a,w,r);
 for(let a of [2n,3n,4n,6n])for(let e=2;e<=12;e++)for(let r=0;r<=12;r++)add(a,a**BigInt(e),r);
 return [...map.values()].sort((x,y)=>{for(let j=0;j<3;j++)if(x[j]!==y[j])return x[j]<y[j]?-1:1;return 0;});
}
function check(a,w,r){
 const memo=new Map(),upMemo=new Map();
 function upper(x){
  const k=key(x);if(upMemo.has(k))return upMemo.get(k);
  let states=new Map([["",[]]]);
  for(let v of x){
   let next=new Map();
   for(let u of states.values()){
    let q=sort([...u,v]);next.set(key(q),q);
    for(let i=0;i<u.length;i++){if(i&&u[i]===u[i-1])continue;let q=[...u];q[i]*=v;sort(q);next.set(key(q),q);}
   }states=next;
  }
  upMemo.set(k,states);return states;
 }
 function mu(x){let k=key(x);if(memo.has(k))return memo.get(k);let s=1n;if(x.length>1){s=0n;for(let [z,y] of upper(x))if(z!==k)s-=mu(y);}memo.set(k,s);return s;}
 let W=sort([w,...Array(r).fill(a)]),UW=upper(W),v=mu(W),coll=0;function assert(x){if(!x)throw Error(key([a,w,r]));}
 if(w===a)assert(v===(r===0?1n:r===1?-1n:0n));
 else{
 assert(v===(r%2?-1n:1n));
 if(r>=2){
 let A=sort([w*a,...Array(r-1).fill(a)]),B=sort([w,a*a,...Array(r-2).fill(a)]),KA=key(A),KB=key(B);
 let UA=upper(A),UB=upper(B);
 assert(KA!==KB);assert([...UW].filter(([k,x])=>x.length===r).map(x=>x[0]).sort().join(";")===[KA,KB].sort().join(";"));
 assert(!UB.has(KA));assert([...UA.keys()].filter(k=>k!==KA).every(k=>UB.has(k)));
 assert([...UW.keys()].every(k=>k===key(W)||UA.has(k)||UB.has(k)));assert([...UA.keys(),...UB.keys()].every(k=>UW.has(k)));
 if([...Array(r-1)].some((_,e)=>w===a**BigInt(e+2)))coll=1;
 }
 }
 if(coll){
   for(let x of new Set(W)){let rest=[...W];rest.splice(rest.indexOf(x),1);let products=new Set([1n]);for(let v of rest)for(let q of [...products])products.add(q*v);assert([...products].some(q=>products.has(x*q)));}
 }
 return key([a,w,r,v,UW.size,coll]);
}
let rows=cases().map(t=>check(...t)),digest=crypto.createHash("sha256").update(rows.join("\n")+"\n").digest("hex");
console.log(`cases=${rows.length} collision=${rows.filter(r=>r.endsWith(",1")).length} digest=${digest}`);
const N=100000, brute=new Map(),pred=new Map();
for(let a=2;a**4<=N;a++)for(let s=4;a**s<=N;s++){
 const n=a**s;pred.set(n,(pred.get(n)||0)+Math.floor(s/2)-1);
 for(let ell=2;ell<=Math.floor(s/2);ell++){
  let W=sort([BigInt(a)**BigInt(ell),...Array(s-ell).fill(BigInt(a))]);if(!brute.has(n))brute.set(n,new Set());brute.get(n).add(key(W));
 }
}
if([...pred].some(([n,c])=>brute.get(n).size!==c)||pred.size!==brute.size)throw Error("count");
let entries=[...pred].sort((a,b)=>a[0]-b[0]),top=entries.reduce((best,x)=>x[1]>best[1]?x:best);
console.log(`n<=${N} distinct_n=${pred.size} new_families=${entries.reduce((s,x)=>s+x[1],0)} max_at_n=(${top[0]}, ${top[1]})`);
