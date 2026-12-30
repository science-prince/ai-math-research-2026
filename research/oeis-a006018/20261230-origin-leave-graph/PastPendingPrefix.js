"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto");
function E(A,W,n){let r=W/2,a=new Int32Array(n);for(let v=1;v<=W;v++)for(let b of A[v])a[n-b]++;
 let e=0;for(let g=1;g<n;g++)e+=Math.abs(a[g]-Math.max(0,r+1-g));return {e,a};}
function audit(W,steps){
 let Q=W,r=Q/2,A=Array.from({length:Q+1},()=>new Set()),first=null,last=null,drop=[],internalChecks=0,missingChecks=0,oldMemberships=0,actualBirthChecks=0;
 let h=crypto.createHash("sha256");
 for(let n=3;n<Q+1+steps;n++){
  let stop=Math.min(Q,n-1),used=new Set(),M=[],U=[],mate=new Int32Array(Q+1),S=new Set();
  for(let a=1;a<=stop;a++)if(!used.has(a)){
   let b=Infinity;for(let z of A[a])if(z>a&&!used.has(z))b=Math.min(b,z);
   if(b===Infinity)U.push(a);else{used.add(a);used.add(b);M.push([a,b]);mate[a]=b;if(b<=Q)mate[b]=a;}
  }
  let en;
  if(n>Q){
   en=E(A,Q,n);
   if(first===null)first=en.e;
   if(en.e!==last){drop.push([n,en.e]);last=en.e;}
   for(let a=1;a<=Q;a++)if(mate[a]){let b=mate[a];assert(A[a].has(b));assert(!S.has(n-b));S.add(n-b);if(b<=Q)internalChecks++;}
   for(let [a,b] of M)assert(used.has(a)&&used.has(b));
   for(let a=1;a<=Q;a++)for(let b of A[a]){
    if(!S.has(n-b)){assert(mate[a]&&mate[a]<b);missingChecks++;}
    if(b>=Q+1||b+r+1>=Q+1){assert(n-b<=r+first);actualBirthChecks++;}
    else{assert(n<=Q+first);oldMemberships++;}
   }
   let Mmiss=0,R=0,Mminus=0;
   for(let g=r;g>=1;g--)if(!S.has(g)){Mmiss++;let e=en.a[g]-(r+1-g);if(e<0)Mminus++;}
   for(let g of S)if(g>r)R++;
   assert.equal(U.length,r+Mmiss-R);
   en.pred=en.e+Math.abs(Mmiss-R)+Mmiss-R-2*Mminus;assert(en.pred<=en.e);
  }
  for(let[a,b]of M){assert(A[a].delete(b));if(b<=Q)assert(A[b].delete(a));}
  for(let a of U){A[a].add(n);if(n<=Q)A[n].add(a);}
  if(en){let ep=E(A,Q,n+1);assert.equal(ep.e,en.pred);h.update(JSON.stringify([n,en.e,ep.e])+"\n");}
 }
 return {Q,steps,first,last,drop,internalChecks,missingChecks,oldMemberships,actualBirthChecks,digest:h.digest("hex")};
}
for(let Q of [2,4,6,14,22,30,38,46,54,62,70,78,94,126])console.log(JSON.stringify(audit(Q,Math.max(512,4*Q))));
