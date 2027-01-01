'use strict';
const assert=require('node:assert/strict');
function setup(w){
 const k=w.length/2,p=Array.from({length:k},()=>[]);
 w.forEach((a,i)=>p[a].push(i));
 return p;
}
function rows(p,m){
 return p.map(([a,b],i)=>{
  let v=m>>i&1?1<<i:0;
  p.forEach(([s,t],j)=>{if(i!==j&&((a<s&&s<b)!==(a<t&&t<b)))v|=1<<j;});
  return v;
 });
}
function rank(M,S){
 const C=M.flatMap((a,i)=>S>>i&1?[a&S]:[]);
 let size=0;
 for(let j=0;j<M.length;j++){
  if(!(S>>j&1))continue;
  const i=C.findIndex(a=>a>>j&1);
  if(i<0)continue;
  const p=C[i];C.splice(i,1);
  for(let z=0;z<C.length;z++)if(C[z]>>j&1)C[z]^=p;
  size++;
 }
 return size;
}
function pop(x){let k=0;while(x){k++;x&=x-1;}return k;}
function components(p,m,S){
 const n=4*p.length,T=new Int16Array(n);
 const w=p.flat().length;
 function set(a,b){T[a]=b;T[b]=a;}
 for(let i=0;i<p.length;i++){
  let [s,t]=p[i];s*=2;t*=2;
  if(!(S>>i&1)){set(s,s+1);set(t,t+1);}
  else if(m>>i&1){set(s,t);set(s+1,t+1);}
  else{set(s,t+1);set(s+1,t);}
 }
 const X=new Uint8Array(n);
 let k=0;
 for(let i=0;i<n;i++)if(!X[i]){
  k++;
  for(let a=i;!X[a];){
   X[a]=1;
   const b=T[a];
   a=(b&1)?(b+1)%n:(b+n-1)%n;
  }
 }
 assert.equal(k%2,0);return k/2;
}
let words=0,real=0,caseCt=0,odd=0;
for(let r=1;r<=5;r++){
 const w=[],cts=Array(r).fill(0);
 function visit(){
  if(w.length===2*r){
   words++;const p=setup(w),N=1<<r;
   for(let m=0;m<N;m++){
    real++;const A=rows(p,m);let k=0;
    for(let S=0;S<N;S++){
     const c=components(p,m,S);caseCt++;
     assert.equal(c,1+pop(S)-rank(A,S));
     if(c===1)k++;
    }
    assert.equal(k%2,+(rank(A.map((a,i)=>a^(1<<i)),N-1)===r));
    odd+=k%2;
   }
   return;
  }
  for(let j=0;j<r;j++){
   if(cts[j]===2)continue;
   cts[j]++;w.push(j);visit();w.pop();cts[j]--;
   if(cts[j]===0)break;
  }
 }
 visit();
}
console.log(JSON.stringify({unlabelledWords:words,signedWords:real,transitionAudits:caseCt,oddCases:odd}));

const F={"literalSpine":24,"switchWord":[0,1,0,2,1,2],"D":[0,2,4,6,8,10],"retained":[0,2,3,5,6,8,9,11,12,14,15,17,18,19,20,21,22,23],"hubPairs":[[0,8],[2,6],[3,14],[5,12],[9,17],[11,15],[18,21],[19,22],[20,23]],"rows":[[0,2,8],[2,4,6],[3,5,14],[2,5,12],[2,9,17],[2,11,15],[2,18,21],[2,19,22],[2,20,23],[1,7,13],[4,10,16],[0,3,23]],"gains":[0,0,0,2,2,2,2,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,6],"witness":[0,24,8,7,6,25,2,3,4,5,27,12,13,14,15,29,11,10,9,28,17,18,30,21,22,31,19,20,32,23]};
const U=F.retained,N=U.length;
const d=new Map(U.map((x,i)=>[x,i])),mate=Array(N).fill(-1);
for(const [a,b] of F.hubPairs){const i=d.get(a),j=d.get(b);mate[i]=j;mate[j]=i;}
const gain=[];
for(let E=0;E<(1<<(N-1));E++){
 let S=0,ok=true,val=0;
 const G=Array.from({length:N},()=>[]);
 const add=(a,b)=>{G[a].push(b);G[b].push(a);};
 add(0,N-1);
 for(let i=0;i+1<N;i++){
  if(!(E>>i&1)){add(i,i+1);continue;}
  const q=(1<<i)|(1<<(i+1));
  if(S&q){ok=false;break;}
  S|=q;val+=2-(U[i+1]-U[i]);
 }
 if(!ok)continue;
 for(let j=0;j<N;j++)if(S>>j&1){
   if(!(S>>mate[j]&1)){ok=false;break;}
   if(j<mate[j])add(j,mate[j]);
 }
 if(!ok)continue;
 let ct=1,q=[0];
 while(q.length){const x=q.pop();for(const y of G[x])if(!(ct>>y&1)){ct|=1<<y;q.push(y);}}
 if(ct===(1<<N)-1)gain.push(val);
}
assert.deepEqual(gain.sort((a,b)=>a-b),F.gains);
assert.equal(gain.filter(x=>x===0).length,3);
const n=F.literalSpine,R=F.rows,W=F.witness;
assert.equal(new Set(W).size,W.length);
assert.equal(W[0],0);assert.equal(W.at(-1),n-1);
const ok=(a,b)=>{
 if(a<n&&b<n)return Math.abs(a-b)===1;
 if(a>=n&&b>=n)return false;
 return R[Math.max(a,b)-n].includes(Math.min(a,b));
};
for(let i=1;i<W.length;i++)assert.ok(ok(W[i-1],W[i]));
assert.ok(R.every(row=>row.length===3&&row.every(x=>!row.includes(x+1))));
assert.equal(Math.min(...Array.from({length:n},(_,i)=>R.filter(r=>r.includes(i)).length+(i===0||i===n-1?1:2))),3);
console.log(JSON.stringify({literalN:n,weightedCycles:gain.length,ties:gain.filter(x=>x===0).length,maxGain:gain.at(-1),validWitness:W.length}));
