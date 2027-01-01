'use strict';
const assert=require('node:assert/strict');
let seed=66124;
function r(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
function gen(v,e){
 const E=[];
 for(let i=1;i<v;i++)E.push([i,r(i)]);
 while(E.length<e){const a=r(v),b0=r(v-1),b=b0+(b0>=a);E.push([a,b]);}
 const H=[];
 for(let i=0;i<v;i++){
   let d=E.filter(x=>x.includes(i)).length;
   while(d<2){H.push(i);d++;}
 }
 if(r(2))H.push(r(v));
 return [E,H];
}
function grades(n,E){
 const P=Array.from({length:n},(_,i)=>i), V=Array(n).fill(0), W=Array(n).fill(0);
 function x(a){while(P[a]!==a)a=P[a];return a;}
 for(const [a,b] of E)P[x(a)]=x(b);
 for(let i=0;i<n;i++)V[x(i)]++;
 for(const [a] of E)W[x(a)]++;
 return {bic:V.reduce((s,v,i)=>s+Math.min(v,W[i]),0),forest:V.reduce((s,v)=>s+(v>0?v-1:0),0)};
}
function count(x){let a=0;while(x){x&=x-1;a++;}return a;}
function literal(v,E,Q){
 let n=v+E.length+2*Q.length;
 const H=E.map(([a,b],j)=>[a,b,v+j]);
 Q.forEach((u,j)=>H.push([u,v+E.length+2*j,v+E.length+2*j+1]));
 let S=new Set([0]);
 for(const [a,b,c] of H){
   let nw=new Set(S);
   for(const mask of S)for(const q of [(1<<a)|(1<<b),(1<<a)|(1<<c),(1<<b)|(1<<c)]){
     if(!(mask&q))nw.add(mask|q);
   }
   S=nw;
 }
 const opt=Math.max(...Array.from(S,count));
 const O=[...S].filter(x=>count(x)===opt).map(x=>((1<<n)-1)^x).sort((a,b)=>a-b);
 return {n,opt,O};
}
let got=0, big=0, iso=0;
for(let rep=0;rep<416;rep++){
 const v=1+r(4), e=v===1?0:v-1+r(5), [E,Q]=gen(v,e), f=literal(v,E,Q);
 assert.equal(f.n-f.opt,Math.abs(v-e));
 let models=[];
 if(v>e)models=Array.from({length:f.n},(_,i)=>1<<i);
 else if(v===e)models=[0];
 else{
  for(let b=0;b<(1<<e);b++){
   if(count(b)!==e-v)continue;
   if(grades(v,E.filter((_,i)=>!(b>>i&1))).bic===v)models.push(b<<v);
  }
 }
 assert.deepEqual(f.O,models);got+=models.length;big+=e>v;
}
for(let d=3;d<=14;d++){
 let masks=new Set();
 for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)masks.add(((1<<d)-1)^((1<<i)|(1<<j)));
 assert.equal(masks.size,d*(d-1)/2);
 assert.ok([...masks].every(x=>count(x)===d-2));iso+=masks.size;
}
console.log(JSON.stringify({literalOptima:416,overfull:big,equalityMasks:got,privateHubUniformMasks:iso}));

let full=0, optTot=0;
for(let rep=0;rep<224;rep++){
 const n=2+r(4), C=[];
 for(let i=0;i<n;i++){
  if(r(5)===1){C.push({only:3+r(3)});continue;}
  const v=1+r(4),e=v===1?0:v-1+r(5),[E,Q]=gen(v,e);
  C.push({v,E,Q});
 }
 const S=[];
 C.forEach((c,i)=>{
  const sites=c.only??(c.v+c.E.length+2*c.Q.length);
  for(let p=0;p<sites;p++)S.push([i,p]);
 });
 for(let j=S.length-1;j>0;j--){const i=r(j+1);[S[i],S[j]]=[S[j],S[i]];}
 const start=1+r(2), all=S.flatMap((_,i)=>i>=start&&i+1<S.length&&(i-start)%2===0?[i]:[]);
 for(let j=all.length-1;j>0;j--){const i=r(j+1);[all[i],all[j]]=[all[j],all[i]];}
 const A=all.slice(0,10), p=A.length, U=(1<<p)-1;
 function r1(b){
  const Y=Array.from({length:n},()=>[]);
  A.forEach((x,j)=>{if(b>>j&1)Y[S[x][0]].push(S[x][1]);});
  return C.reduce((s,c,i)=>{
   if(c.only)return s+Math.min(c.only-2,Y[i].length);
   const {v,E}=c,e=E.length;
   if(e<v)return s+Math.min(1,Y[i].length);
   if(e===v)return s;
   const removed=new Set(Y[i].filter(x=>v<=x&&x<v+e).map(x=>x-v));
   return s+removed.size-v+grades(v,E.filter((_,h)=>!removed.has(h))).bic;
  },0);
 }
 function r2(b){return grades(n,A.flatMap((x,j)=>b>>j&1?[[S[x-1][0],S[x+1][0]]]:[])).forest;}
 let mx=0,min=p;
 for(let b=0;b<=U;b++){
  const d=count(b), x=r1(b), y=r2(b);
  if(x===d&&y===d)mx=Math.max(mx,d);
  min=Math.min(min,x+r2(U^b));
 }
 assert.equal(mx,min);
 const tgt=C.reduce((s,c)=>s+(c.only?c.only-2:Math.abs(c.v-c.E.length)),0);
 full+=mx===tgt;optTot+=mx;
}
console.log(JSON.stringify({independentRankSumAudits:224,optTot,full}));

const F={"rows":[[1,7,11],[1,9,11],[1,8,11],[0,3,5],[5,10,12],[4,6,12],[0,2,4]],"pairs":[[1,[1,9]],[2,[8,11]],[3,[0,3]],[4,[5,10]],[5,[6,12]],[6,[2,4]]],"omit":7,"closedCount":5,"shift":17823};
const n=13, U=Array.from({length:n},(_,i)=>i).filter(i=>i!==F.omit);
const H=Array.from({length:n+F.rows.length},()=>[]);
const add=(u,v)=>{H[u].push(v);H[v].push(u);};
for(let x=0;x<n-1;x++)add(x,x+1);
F.rows.forEach((row,h)=>row.forEach(x=>add(n+h,x)));
assert.equal(Math.min(...H.map(h=>h.length)),3);
let best=[],seenPaths=0,path=[0];
function dfs(x,visited){
 if(x===n-1){seenPaths++;if(path.length>best.length)best=path.slice();return;}
 for(const y of H[x])if(!(visited>>y&1)){path.push(y);dfs(y,visited|1<<y);path.pop();}
}
dfs(0,1);
assert.ok(best.length>n);
console.log(JSON.stringify({literalSpine:13,minimumDegree:3,pathCount:seenPaths,best}));
