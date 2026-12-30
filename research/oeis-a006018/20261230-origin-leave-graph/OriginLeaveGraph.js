"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto");
const N=+process.argv[2]||400,b=x=>x===0?2:x===2?0:x;
function square(){
 const C=Array.from({length:N},()=>new Int32Array(N)),cols=Array.from({length:N},(_,i)=>new Set([b(i)]));
 for(let i=0;i<N;i++)C[i][0]=C[0][i]=b(i);
 for(let a=1;a<N;a++){let row=new Set([b(a)]);
  for(let x=1;x<N;x++){let y=0;while(row.has(y)||cols[x].has(y))y++;C[a][x]=y;row.add(y);cols[x].add(y);}
 }
 return C;
}
function scan(A,n,Q){
 const stop=Math.min(Q,n-1),used=new Uint8Array(n),M=[],U=[];
 for(let a=1;a<=stop;a++)if(!used[a]){
  let mate=n;
  for(let b of A[a])if(b>a&&!used[b])mate=Math.min(mate,b);
  if(mate===n)U.push(a);else{used[a]=used[mate]=1;M.push([a,mate]);}
 }
 return {M,U};
}
function step(A,n,{M,U}){for(let [a,b] of M){assert(A[a].delete(b));assert(A[b].delete(a));}
 for(let a of U){assert(!A[a].has(n));A[a].add(n);A[n].add(a);}
}
function bip(A,n){let lab=new Uint8Array(n);for(let a=1;a<n;a++)if(!lab[a]){
 lab[a]=1;let q=[a];for(let i=0;i<q.length;i++){let x=q[i];for(let y of A[x]){
  if(!lab[y]){lab[y]=3-lab[x];q.push(y);}else if(lab[y]===lab[x])return false;
 }}}
 return true;
}
const C=square(),adj=()=>Array.from({length:N},()=>new Set()),A=adj(),Qlist=[3,7,15,31,63,127].filter(q=>q<N),proj=Qlist.map(adj),lastAge=Qlist.map(()=>0);
let nonbip=-1,edgeChecks=0,oldChoices=0,projectedChecks=0,degreeChecks=0,triChecks=0;let hashes=crypto.createHash("sha256"),samples=[];
for(let n=3;n<N;n++){
 assert.equal(C[n][0],n);assert.equal(C[n][n],0);
 for(let a=1;a<n;a++){
  assert.equal(A[a].size%2,(n-(a<=2?1:0))%2);degreeChecks++;
  for(let z=a+1;z<n;z++){
   assert.equal(C[a][z],C[z][a]);assert.equal(A[a].has(z),C[a][z]>=n);assert.equal(A[z].has(a),A[a].has(z));edgeChecks++;
   if(A[a].has(z))for(let c of A[a]){assert(!A[z].has(c));triChecks++;}
  }
 }
 if(nonbip<0&&!bip(A,n))nonbip=n;
 const {M,U}=scan(A,n,n-1);
 const partner=new Int32Array(n);
 for(let[a,z]of M)partner[a]=z,partner[z]=a;
 for(let a=1;a<n;a++){
  assert.equal(C[n][a],C[a][n]);
  if(partner[a])assert.equal(C[n][a],partner[a]);else assert(C[n][a]>n);
  oldChoices++;
 }
 assert.equal(U.length,n-1-2*M.length);
 for(let a of U)for(let z of U)assert(!A[a].has(z));
 for(let p=0;p<Qlist.length;p++){
  let Q=Qlist[p],P=proj[p],stop=Math.min(Q,n-1);
  for(let a=1;a<n;a++){
   if(a<=Q)assert.equal(P[a].size,A[a].size);
   for(let z of P[a])assert(a<=Q||z<=Q),assert(A[a].has(z)),projectedChecks++;
   for(let z of A[a])if(a<=Q||z<=Q)assert(P[a].has(z));
  }
  let got=scan(P,n,Q);
  assert.deepEqual(got.M,M.filter(([a])=>a<=Q));assert.deepEqual(got.U,U.filter(a=>a<=Q));
  if(n===N-1)for(let a=1;a<=stop;a++)for(let z of P[a])lastAge[p]=Math.max(lastAge[p],n-z);
  step(P,n,got);
 }
 if(n<=14||n===N-1)samples.push({n,edges:A.reduce((s,x)=>s+x.size,0)/2,match:M,unmatched:U});
 hashes.update(JSON.stringify({n,M,U})+"\n");
 step(A,n,{M,U});
}
console.log(JSON.stringify({N,edgeChecks,oldChoices,projectedChecks,degreeChecks,triChecks,nonbip,Qlist,lastAge,digest:hashes.digest("hex"),samples:samples.map(({n,edges,match,unmatched})=>({n,edges,match:match.length,unmatched:unmatched.length,firstPair:match[0]??null,firstUnmatched:unmatched.slice(0,8)}))}));
