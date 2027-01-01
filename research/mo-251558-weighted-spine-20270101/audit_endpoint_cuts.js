'use strict';
const assert=require('node:assert/strict');
let rng=391829;
function ran(n){rng=(Math.imul(rng,1664525)+1013904223)|0;return ((rng>>>9)%n);}
function shuffle(a) {for(let i=a.length-1;i>0;i--){const j=ran(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
function build(specs){
 const H=[], S=[], C=[];
 for(let j=0;j<specs.length;j++){
  const [cycle,k]=specs[j], base=H.length, L=[];
  for(let i=0;i<k;i++)H.push({cnt:0,c:j});
  function site(choices){const p={choices,c:j,key:S.length};S.push(p);L.push(p);for(const h of choices)H[h].cnt++;}
  for(let u=0;u<k-(cycle?0:1);u++)site([base+u,base+(u+1)%k]);
  for(let u=0;u<k;u++)while(H[base+u].cnt<3)site([base+u]);
  C.push(L);
 }
 return {H,S,C};
}
// An independent slot matching instead of orienting any auxiliary path/cycle.
function slotMatch(H,word,skips,forced=new Map()){
 const O=word.filter(s=>!skips.has(s.key)), A=new Int16Array(2*H.length).fill(-1);
 function augment(i,seen){
  const p=O[i], hh=forced.has(p.key)?[forced.get(p.key)]:p.choices;
  for(const h of hh)for(const k of [2*h,2*h+1]){
   if(seen[k])continue;seen[k]=1;
   if(A[k]===-1||augment(A[k],seen)){A[k]=i;return true;}
  }
  return false;
 }
 if(O.length!==A.length)return null;
 for(let i=0;i<O.length;i++)if(!augment(i,new Uint8Array(A.length)))return null;
 const pos=new Map(word.map((p,i)=>[p.key,i]));
 const M=[];
 for(let i=0;i<A.length;i+=2)M.push([pos.get(O[A[i]].key),pos.get(O[A[i+1]].key)]);
 return M;
}
function smallCubic(word,M,omission){
 const U=word.map((_,i)=>i).filter(i=>!omission.has(i)), pos=new Map(U.map((t,i)=>[t,i])), n=U.length, A=Array.from({length:n},()=>[]);
 function edge(i,j,w){A[i].push([j,w]);A[j].push([i,w]);}
 for(let i=0;i<n-1;i++)edge(i,i+1,U[i+1]-U[i]);
 for(const [p,q] of M)edge(pos.get(p),pos.get(q),2);
 let count=0, cols=[];
 function walk(x,seen,l){
  if(x===n-1){if(seen===(1<<n)-1){cols.push(l+1-word.length);count++;}return;}
  for(const [y,w] of A[x])if(!(seen>>y&1))walk(y,seen|1<<y,l+w);
 }
 walk(0,1,0);
 assert.equal(count%2,0);assert.ok(cols.some(g=>g>0));assert.ok(cols.every(g=>g>=0));
 return count;
}

function quotient(U,M,defects) {
 const N=U.length, at=new Map(U.map((x,i)=>[x,i]));
 const pair=new Int16Array(N).fill(-1);
 for(const [a,b] of M){const i=at.get(a),j=at.get(b);pair[i]=j;pair[j]=i;}
 assert.equal(pair.filter(x=>x===-1).length,defects.length);
 assert.ok(defects.every(x=>pair[at.get(x)]===-1));
 let feasible=0, values=[];
 for(let bits=0;bits<(1<<(N-1));bits++){
  const graph=Array.from({length:N},()=>[]);let cut=0, loss=0, valid=true;
  function edge(a,b){graph[a].push(b);graph[b].push(a);}
  edge(0,N-1);
  for(let i=0;i<N-1;i++){
   if(!(bits>>i&1)){edge(i,i+1);continue;}
   const x=(1<<i)|(1<<(i+1));
   if(cut&x||pair[i]<0||pair[i+1]<0){valid=false;break;}
   cut|=x;loss+=U[i+1]-U[i]-2;
  }
  if(!valid)continue;
  for(let i=0;i<N;i++)if(cut>>i&1){
   if(!(cut>>pair[i]&1)){valid=false;break;}
   if(pair[i]>i)edge(i,pair[i]);
  }
  if(!valid)continue;
  assert.ok(graph.every(g=>g.length===2));
  feasible++;
  let seen=1,q=[0];
  while(q.length){for(const u of graph[q.pop()])if(!(seen>>u&1)){seen|=1<<u;q.push(u);}}
  if(seen===(1<<N)-1)values.push(0-loss);
 }
 assert.equal(values.length%2,0);
 assert.ok(values.includes(0));
 return {values:values.sort((a,b)=>a-b),feasible};
}
function original(n,rows){
 const G=Array.from({length:n+rows.length},()=>[]);
 function edge(a,b){G[a].push(b);G[b].push(a);}
 for(let i=0;i<n-1;i++)edge(i,i+1);
 rows.forEach((r,j)=>r.forEach(x=>edge(x,n+j)));
 const path=[0];let best=[], cnt=0;
 function dfs(i,used){
  if(i===n-1){cnt++;if(path.length>best.length)best=path.slice();return;}
  for(const j of G[i])if(!(used>>j&1)){path.push(j);dfs(j,used|(1<<j));path.pop();}
 }
 assert.equal(Math.min(...G.map(l=>l.length)),3);
 dfs(0,1);
 return {best,cnt};
}
const U=Array.from({length:15},(_,i)=>i).filter(x=>x!==11);
const rows=[[0,2,7],[0,3,13],[1,5,11],[1,9,12],[4,8,14],[6,10,14]];
const M=[[2,7],[3,13],[1,5],[9,12],[4,8],[6,10]];
assert.deepEqual(quotient(U,M,[0,14]).values,[0,3,4,6]);
console.log(JSON.stringify({fixture:"two root",original:original(15,rows)}));
let f=null;
for(let j=0;j<4000&&!f;j++){
 const {H,S,C}=build([[false,2],[false,2],[true,2]]);
 const a=C[0].find(x=>x.choices.length===2), b=C[2].find(x=>x.choices.length===2);
 const word=[a,...shuffle(S.filter(x=>x!==a&&x!==b)),b], pos=new Map(word.map((x,i)=>[x.key,i]));
 const r=H.map((_,h)=>word.flatMap((x,i)=>x.choices.includes(h)?[i]:[]));
 if(r.some(row=>row.some(i=>row.includes(i+1))))continue;
 const p=word.findIndex((s,i)=>i>0&&i<word.length-1&&s.c===1&&(new Set([word[i-1].c,word[i+1].c]).size===2));
 if(p===-1)continue;
 const ms=slotMatch(H,word,new Set([a.key,word[p].key]));
 assert.ok(ms);
 const T=word.map((_,i)=>i).filter(i=>i!==p);
 const qt=quotient(T,ms,[0]);
 assert.ok(qt.values.some(x=>x>0)&&qt.values.every(x=>x>=0));
 f={n:word.length,rows:r,omit:p,M:ms,qt,exact:original(word.length,r)};
}
assert.ok(f);
console.log(JSON.stringify({fixture:"single endpoint root",...f}));
const stats=[0,0,0], occ=[0,0,0];
for(let j=0;j<804;j++){
 const defects=ran(3), n=4+2*ran(6)+(defects===1?1:0);
 const R=[0];for(let i=1;i<n;i++)R.push(R[i-1]+1+(ran(7)<4?0:ran(4)));
 const D=defects===2?[0,R.at(-1)]:defects===1?[ran(2)?0:R.at(-1)]:[];
 const E=shuffle(R.filter(x=>!D.includes(x)));
 const M=[];
 for(let i=0;i<E.length;i+=2)M.push(E.slice(i,i+2));
 const q=quotient(R,M,D);
 stats[defects]++;occ[defects]+=q.values.length;
}
console.log(JSON.stringify({independentClosedCode:stats,uniqueForcedClosurePaths:occ}));
