'use strict';
const assert=require('node:assert/strict');
const fixtures=[{"name":"official13","n":13,"rows":[[0,2,8],[0,7,9],[1,4,6],[1,5,11],[3,8,12],[7,10,12]],"omit":[4],"pair":[[0,2],[7,9],[1,6],[5,11],[3,8],[10,12]],"maxExpected":-1,"zeroExpected":1},{"name":"adjacent_gaps10","n":10,"rows":[[2,8,4],[0,5,3],[1,7,9],[6,9,0]],"omit":[3,4],"pair":[[2,8],[0,5],[1,7],[6,9]],"maxExpected":-1,"zeroExpected":1},{"name":"disconnected_tie10","n":10,"rows":[[1,8,4],[3,6,0],[0,5,2],[4,9,7],[0,2,7,9]],"omit":[2,7],"pair":[[1,8],[3,6],[0,5],[4,9]],"maxExpected":0,"zeroExpected":1}];
function cutAudit(R,M){
 const n=R.length, ix=new Map(R.map((v,i)=>[v,i]));
 const rs=M.map(([a,b])=>[ix.get(a),ix.get(b)]);
 const gaps=R.slice(1).map((x,i)=>x-R[i]-1), gains=[], scores=[];
 for(let bits=0;bits<(1<<(n-1));bits++){
  let missing=0, count=0, erasedHoles=0, ok=true;
  const G=Array.from({length:n},()=>[]);
  function edge(a,b){G[a].push(b);G[b].push(a);}
  edge(0,n-1);
  for(let e=0;e<n-1;e++){
   if(bits>>e&1){
    const z=(1<<e)|(1<<(e+1));
    if(missing&z){ok=false;break;}
    missing|=z;count++;erasedHoles+=gaps[e];
   }else edge(e,e+1);
  }
  if(!ok)continue;
  let used=0;
  for(const [a,b] of rs){
   const x=missing>>a&1, y=missing>>b&1;
   if(x!==y){ok=false;break;}
   if(x){edge(a,b);used++;}
  }
  if(!ok)continue;
  assert.equal(used,count);
  assert.ok(G.every(g=>g.length===2));
  scores.push(erasedHoles-count);
  let stack=[0], seen=1;
  while(stack.length){
    const v=stack.pop();
    for(const w of G[v])if(!(seen>>w&1)){stack.push(w);seen|=1<<w;}
  }
  if(seen===(1<<n)-1)gains.push(count-erasedHoles);
 }
 assert.equal(gains.length%2,0);
 assert.ok(gains.includes(0));
 const maxOther=scores.length<2?null:Math.max(...scores.slice(1));
 if(maxOther===null||maxOther<0||(maxOther===0&&gains.filter(x=>x===0).length%2)){
   assert.ok(gains.some(g=>g>0));
 }
 return {gains:gains.sort((a,b)=>a-b),pm:scores.length,maxOther};
}
function literalOriginal(f){
 const A=Array.from({length:f.n+f.rows.length},()=>[]);
 const edge=(a,b)=>{A[a].push(b);A[b].push(a);};
 for(let x=0;x+1<f.n;x++)edge(x,x+1);
 for(let h=0;h<f.rows.length;h++)for(const x of f.rows[h])edge(x,f.n+h);
 let best=[], total=0, path=[0];
 const go=(x,used)=>{
  if(x===f.n-1){total++;if(path.length>best.length)best=path.slice();return;}
  for(const y of A[x])if(!(used>>y&1)){path.push(y);go(y,used|(1<<y));path.pop();}
 };
 go(0,1);return {best,total};
}
for(const f of fixtures){
 const R=Array.from({length:f.n},(_,i)=>i).filter(i=>!f.omit.includes(i));
 const r=cutAudit(R,f.pair), best=literalOriginal(f);
 assert.ok(r.gains.filter(x=>x===0).length===f.zeroExpected);
 assert.ok(r.maxOther<=f.maxExpected);
 assert.ok(best.best.length>=f.n+Math.max(...r.gains));
 console.log(JSON.stringify({fixture:f.name,...r,maxOriginal:best.best.length,paths:best.total,example:best.best}));
}
let state=0x72416bca>>>0;
function next(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>12)%n;}
let strict=0,weak=0, tie=0;
for(let rep=0;rep<512;rep++){
 const n=4+2*next(6);
 const R=[0];
 for(let i=1;i<n;i++)R.push(R[i-1]+1+(next(8)<4?0:next(4)));
 const m=R.slice();
 for(let i=m.length-1;i>0;i--){const j=next(i+1);[m[i],m[j]]=[m[j],m[i]];}
 const M=Array.from({length:n/2},(_,i)=>m.slice(2*i,2*i+2));
 const a=cutAudit(R,M);
 strict+=a.maxOther===null||a.maxOther<0;
 weak+=a.maxOther===0 && a.gains.filter(x=>x===0).length%2===1;
 tie+=a.maxOther===0;
}
console.log(JSON.stringify({randomCutAudits:512,strict,additionalOddTie:weak,ties:tie}));

// Exhaust balanced b-assignments; independently compare to owner-transition reach.
let splitFixed=0,mixed=0,ownerEdges=0,pos=0;
for(let rep=0;rep<1600;rep++){
 const k=2+next(4), n=2*k;
 const rows=Array.from({length:n},(_,i)=>{
   const ss=new Set([i>>1]);
   for(let h=0;h<k;h++)if(next(4)===0)ss.add(h);
   return [...ss];
 });
 const cnt=Array(k).fill(0), out=[], curr=Array(n).fill(-1);
 function visit(i){
  if(i===n){out.push(curr.slice());return;}
  for(const h of rows[i])if(cnt[h]<2){cnt[h]++;curr[i]=h;visit(i+1);cnt[h]--;}
 }
 visit(0);assert.ok(out.length>=1);
 const reach=Array.from({length:k},(_,i)=>1<<i);
 for(let i=0;i<n;i++)for(const h of rows[i])reach[i>>1]|=1<<h;
 for(let i=0;i<k;i++)for(let j=0;j<k;j++)if(reach[j]>>i&1)reach[j]|=reach[i];
 for(let i=0;i<n;i++)for(const h of rows[i]){
   ownerEdges++;
   assert.equal(out.some(a=>a[i]===h),Boolean(reach[h]>>(i>>1)&1));
 }
 let a=next(n), b=next(n-1);if(b>=a)b++;
 if(out.every(s=>s[a]===s[b])){
  assert.ok(out.every(s=>s[a]===out[0][a]&&s[b]===out[0][a]));
  splitFixed++;
 }else mixed++;
 pos+=out.length;
}
console.log(JSON.stringify({bassignments:pos,checks:1600,ownerEdges,fixedTwin:splitFixed,mixed}));
