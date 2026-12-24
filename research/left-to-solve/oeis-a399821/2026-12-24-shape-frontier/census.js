'use strict';
/*
 * Exact half-grid a(n) shape census, 0 <= n <= 8.
 *   node census.js          # compact results and joint exclusion
 *   node census.js --words  # append the complete normalized word lists
 * Known valid lower cuts are from OEIS, but every survivor is revalidated.
 */
const {createHash}=require('node:crypto');
const assert=require('node:assert/strict');
function census(n,{kind='count',floor=1,cutoff=Infinity,method='fast',shapes=true,minimumLength=1,minimumSpan=0}={}) {
 function primesTo(t){
  const out=[];for(let p=2;p<=t;p++){let ok=true;for(const q of out){if(q*q>p)break;if(p%q===0){ok=false;break;}}if(ok)out.push(p);}return out;
 }
 if(n===0)return {best:1,orient:1,classes:1,spans:{0:1},leaf:[""],nodes:[]};
 const P=primesTo(6000).slice(1);
 let M=1,roots;
 let base=0;
 for(;;){
  M*=P[base++];
  const S=new Uint8Array(M).fill(1);
  for(let j=0;j<base;j++){const p=P[j];for(let x=0;x<M;x+=p)S[x]=0;}
  const w=[];for(let x=0;x<M;x++)if(S[x])w.push(x);
  const cuts=[];
  for(let i=0;i<w.length;i++) {const next=i+1<w.length?w[i+1]:w[0]+M;if(next-w[i]>n)cuts.push(i);}
  if(cuts.length){const z=w.concat(w.map(x=>x+M));roots=cuts.map((c,i)=>z.slice(c+1,(cuts[i+1]??(cuts[0]+w.length))+1));break;}
 }
 let best=floor, nodes=0, terminals=0, leaves=new Set(), nm=0, splits=0;
 const depth=new Array(P.length+1).fill(0);
 function score(a){return kind==='count'?a.length:2*(a.at(-1)-a[0]);}
 function accept(a,s){
  terminals++;
  if(s>best){best=s;leaves.clear();}
  if(shapes) { let str='';for(let i=1;i<a.length;i++)str+=String.fromCharCode(96+a[i]-a[i-1]); leaves.add(str); }
 }
 function visit(a,k) {
  nodes++;depth[k]++;
  const s=score(a);
  if(s<best||a.length<minimumLength||2*(a.at(-1)-a[0])<minimumSpan)return;
  const p=P[k]??Infinity;
  if(p>a.length || p>cutoff){accept(a,s);return;}
  if(method==='explicit'||p<=n){
   const occupied=new Uint8Array(p);
   for(const x of a)occupied[x%p]=1;
   if(occupied.includes(0)){visit(a,k+1);return;}
   splits++;
   for(let r=0;r<p;r++){
    let b=[];
    for(const x of a)if(x%p!==r){if(b.length&&x-b.at(-1)>n){if(score(b)>=best)visit(b,k+1);b=[];}b.push(x);}
    if(b.length>=minimumLength&&score(b)>=best)visit(b,k+1);
   }
   return;
  }
  const L=a.length, count=new Int32Array(p),start=new Int32Array(p),seenAtCut=new Int32Array(p), out=[];
  for(let i=0;i<L;i++) {
   const r=a[i]%p;
   if(i>0&&i+1<L&&a[i+1]-a[i-1]>n){
    const len=i-start[r]-count[r]+seenAtCut[r];
    if(len>=minimumLength&&2*(a[i-1]-a[start[r]])>=minimumSpan&&((kind==='count'&&len>=best)||(kind==='span'&&2*(a[i-1]-a[start[r]])>=best)))out.push([r,start[r],i]);
    start[r]=i+1;seenAtCut[r]=count[r]+1;
   }count[r]++;
  }
  if(count.includes(0)){visit(a,k+1);return;}
  splits++;
  for(let r=0;r<p;r++) {
   const len=L-start[r]-count[r]+seenAtCut[r];
   if(len>=minimumLength&&2*(a[L-1]-a[start[r]])>=minimumSpan&&((kind==='count'&&len>=best)||(kind==='span'&&2*(a[L-1]-a[start[r]])>=best)))out.push([r,start[r],L]);
  }
  for(const [r,j,l] of out){
   const b=[];for(let i=j;i<l;i++)if(a[i]%p!==r)b.push(a[i]);
   if(b.length>=minimumLength&&score(b)>=best)visit(b,k+1);
  }
 }
 roots.sort((a,b)=>score(b)-score(a));
 for(const a of roots)visit(a,base);
 const spans={},cls=new Set();
 for(const w of leaves){const r=w.split('').reverse().join('');cls.add(w<r?w:r);let d=0;for(const c of w)d+=2*(c.charCodeAt(0)-96);spans[d]=(spans[d]??0)+1;}
 return {n,kind,cutoff,best,orient:leaves.size,classes:cls.size,spans,base:P.slice(0,base),M,roots:roots.map(a=>a.length),nodes,terminals,splits,depth:depth.slice(0,depth.findLastIndex(x=>x>0)+1),leaf:[...leaves].sort()};
}
const K=[1,2,6,19,41,75,165,253,391];
const C=[1,1,1,6,6,6,32,66,554];
const R=[1,1,1,3,3,3,16,33,277];
function check(w,n){
 const A=[0];for(const c of w) {
  const d=c.charCodeAt(0)-96;assert(d>=1&&d<=n);
  A.push(A.at(-1)+2*d);
 }
 const L=A.length;
 for(let p=2;p<=L;p++){
  let prime=true;for(let q=2;q*q<=p;q++) if(p%q===0){prime=false;break;}
  if(prime)assert(new Set(A.map(x=>x%p)).size<p);
 }
 return [L,A.at(-1)];
}
function digest(words){return createHash('sha256').update(words.join('\n')+'\n').digest('hex');}
const all=[];
for(let n=0;n<=8;n++){
 const {leaf,...meta}=census(n,{floor:K[n]});
 assert(n===0||Math.max(...meta.roots)<=6000);
 assert.equal(meta.best,K[n]);assert.equal(meta.orient,C[n]);assert.equal(meta.classes,R[n]);
 for(const w of leaf) assert.equal(check(w,n)[0],K[n]);
 const sha256=digest(leaf);
 console.log(JSON.stringify({...meta,sha256}));
 all.push(leaf);
}
const {leaf,...meta}=census(8,{kind:'count',floor:382,minimumSpan:2954});
assert.equal(meta.best,382);assert.equal(meta.orient,18);assert.equal(meta.classes,9);
assert.deepEqual(meta.spans,{2958:18});
for(const w of leaf)assert.deepEqual(check(w,8),[382,2958]);
console.log(JSON.stringify({...meta,minimumSpan:2954,sha256:digest(leaf)}));
if(process.argv.includes('--words'))console.log(JSON.stringify({sizeMaximizers:all,longSpanSizeMaximizers:leaf}));
