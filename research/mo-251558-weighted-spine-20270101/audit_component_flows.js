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
let perOdd=0, fixed=0, ham=0, ext=0;
for(let j=0;j<672;j++){
 const {H,S,C}=build([[false,1+ran(4)],[true,2+ran(4)],...Array.from({length:ran(3)},()=>[true,2+ran(3)])]);
 const E=shuffle(S.filter(p=>p.choices.length===2)), s=E[0],t=E[1];
 const word=[s,...shuffle(S.filter(p=>p!==s&&p!==t)),t];
 const p=word.findIndex((s,i)=>i>0&&i<word.length-1&&s.c===0&&(word[i-1].c!==0||word[i+1].c!==0));
 assert.ok(p>0);
 const a=word[p-1],b=word[p+1], F=new Set([word[p].key]);
 let M=null;
 for(const h of a.choices)for(const k of b.choices)if(h!==k&&!M)M=slotMatch(H,word,F,new Map([[a.key,h],[b.key,k]]));
 assert.ok(M);assert.ok(M.every(([i,k])=>!(Math.min(i,k)===p-1&&Math.max(i,k)===p+1)));
 if(a.c===b.c)fixed++;
 if(word.length<=16){ham+=smallCubic(word,M,new Set([p]));ext++;}
 perOdd++;
}
console.log(JSON.stringify({oneOdd_slotMatching:perOdd,sameEven:fixed,exactCompressed:ext,ham}));
let multi=0;
for(let j=0;j<160;j++){
 const k=2+ran(8);
 const {H,C}=build([[true,2+ran(3)],...Array.from({length:k},()=>[false,1+ran(5)]),[true,2+ran(3)]]);
 for(const block of C)shuffle(block);
 function frontShared(block,atEnd){
  const i=block.findIndex(p=>p.choices.length===2);
  const p=block.splice(i,1)[0];if(atEnd)block.push(p);else block.unshift(p);
 }
 frontShared(C[0],false);frontShared(C[C.length-1],true);
 const word=C.flat(), O=C.filter((_,i)=>i>0&&i<C.length-1).map(b=>b.at(-1).key);
 const M=slotMatch(H,word,new Set(O));assert.ok(M);
 const om=word.map((x,i)=>O.includes(x.key)?i:null).filter(x=>x!==null);
 assert.equal(om.length,k);
 assert.ok(om.every((i,k)=>k===0||i>om[k-1]+1));
 for(const [p,q] of M)assert.equal(word[p].c,word[q].c);
 for(const i of om)assert.equal(word[i+1].c,word[i-1].c+1);
 multi++;
}
console.log(JSON.stringify({multiOdd_slotMatching:multi}));

function rank(n,edges){
 const p=Array.from({length:n},(_,i)=>i);let r=0;
 function root(x){while(p[x]!==x)x=p[x];return x;}
 for(let [a,b] of edges){
  a=root(a);b=root(b);if(a!==b){p[a]=b;r++;}
 }
 return r;
}
let pass=0, bad=0;
for(let rep=0;rep<2400;rep++){
 const n=2+ran(6), m=1+ran(5);
 const lists=Array.from({length:m},()=>Array.from({length:1+ran(4)},()=>[ran(n),ran(n)]));
 let hall=true;
 for(let s=1;s<(1<<m);s++){
  const chosen=lists.filter((_,i)=>s>>i&1);
  if(rank(n,chosen.flat())<chosen.length){hall=false;break;}
 }
 function find(i,S){
  if(i===m)return true;
  for(const e of lists[i])if(rank(n,[...S,e])===i+1&&find(i+1,[...S,e]))return true;
  return false;
 }
 assert.equal(hall,find(0,[]));if(hall)pass++;else bad++;
}
console.log(JSON.stringify({RadoForestCutAudits:2400,pass,bad}));
