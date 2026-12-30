"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto");
function audit(m,r,rows){
 assert(m>=1&&r>=1&&rows.length===2*r);
 const L=m+r-1,oldA=new Map(),nextA=new Map(),births=new Set();
 const inc=(a,x)=>a.set(x,(a.get(x)||0)+1);
 for(let row of rows)for(let x of row)inc(oldA,x);
 for(let row0 of rows){
  let row=new Set(row0);
  if(!row.delete(0)){let g=m;while(row.has(g)||births.has(g))g++;assert(!births.has(g)&&!row.has(g));row.add(g);births.add(g);}
  for(let x of row)inc(nextA,x-1);
 }
 const f=g=>g<m?r:g<=L?L-g:0,err=(a,g)=>(a.get(g)||0)-f(g);
 const support=new Set([...oldA.keys(),...nextA.keys(),...Array.from({length:L+2},(_,x)=>x)]);
 let E=0,E2=0;for(let g of support){E+=Math.abs(err(oldA,g));E2+=Math.abs(err(nextA,g));}
 let missing=[],R=0;
 for(let g=L;g>=m;g--)if(!births.has(g))missing.push(g);
 for(let g of births)if(g>L)R++;
 let M=missing.length,Mp=0,e0=err(oldA,0);
 assert(M-R===e0);
 for(let [k,g] of missing.entries()){
  assert(err(oldA,g)>=R-k);
  if(err(oldA,g)>0)Mp++;
 }
 assert(Mp>=Math.min(M,R));
 assert.equal(E2-E,-Math.abs(e0)+M-2*Mp+R);
 assert(E2<=E);
 if(E===0){assert(E2===0);assert.equal(births.size,r);for(let g=m;g<=L;g++)assert(births.has(g));}
 return [E,E2,R,M,Mp,e0];
}
function exhaust(m,r,W){
 let n=1<<W,total=n**(2*r),eq=0,drop=0,stable=0,hash=crypto.createHash("sha256");
 for(let index=0;index<total;index++){
  let rows=[],z=index;for(let i=0;i<2*r;i++){let v=z%n;z=Math.floor(z/n);rows.push(Array.from({length:W},(_,j)=>j).filter(j=>v>>j&1));}
  let a=audit(m,r,rows);if(a[0]===a[1])eq++;else drop++;if(a[0]===0)stable++;
  hash.update(a.join(",")+";");
 }
 return {m,r,W,total,eq,drop,stable,digest:hash.digest("hex")};
}
let seed=123456789;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)|0;return seed>>>0;};
function random(m,r,W,total){
 let eq=0,drop=0,stable=0,hash=crypto.createHash("sha256");
 for(let i=0;i<total;i++){
  let rows=Array.from({length:2*r},()=>Array.from({length:W},(_,x)=>x).filter(()=>((rand()>>>16)%3===0)));let a=audit(m,r,rows);
  if(a[0]===a[1])eq++;else drop++;if(a[0]===0)stable++;
  hash.update(a.join(",")+";");
 }
 return {m,r,W,total,eq,drop,stable,digest:hash.digest("hex")};
}
for(let a of [[1,1,4],[2,1,5],[1,2,4],[2,2,4]])console.log(JSON.stringify(exhaust(...a)));
for(let m of [4,8,20])console.log(JSON.stringify(random(m,4,m+10,10000)));
