/* Exact prefix witnesses for the six-power seed; Node.js >=18. */
"use strict";
const clock=Date.now(), D=[1,2,4,8,16,32], M=32;
const early=[256,320,384,448,512,704,832,896,960,1024], LIMIT=early.at(-1)+1;
const key=a=>a.reduce((s,x)=>s*33+x,0), check=(p,s)=>{if(!p)throw Error(s);};
function next(a){
 const B=[];
 for(let i=1;i<a.length;i++)for(let j=0;j<i;j++){
   const q=a.slice();q[i]-=q[j];if(q[i])q.sort((x,y)=>x-y);else q.splice(i,1);
   B.push(q);
 }
 return B;
}
const seen=new Map(), todo=[], roots=[];
function add(a){const k=key(a);if(!seen.has(k)){seen.set(k,a);todo.push(a);}}
for(let i=1;i<64;i++){const a=D.filter((_,j)=>i>>j&1);roots.push(a);add(a);}
while(todo.length)for(const a of next(todo.pop()))add(a);
const sum=a=>a.reduce((u,v)=>u+v,0), A=[...seen.values()].sort((a,b)=>sum(a)-sum(b)||key(a)-key(b)), IX=new Map(A.map((a,i)=>[key(a),i]));
const adjacent=A.map(a=>[...new Set(next(a).map(b=>IX.get(key(b))))]);
check(A.length===22338&&adjacent.every((R,i)=>R.every(j=>j<i)),"closure many rows");
const memo=new Map();
function isP(a){
 const k=key(a),v=memo.get(k);
 if(v!==undefined)return v;
 let r=1;for(const b of next(a))if(isP(b)){r=0;break;}
 memo.set(k,r);return r;
}
check(roots.every(isP),"six-power seed not hereditary");
const F=A.map(a=>{
 const f=new Uint8Array(LIMIT);f[0]=isP(a);
 for(let n=1;n<=M;n++)f[n]=isP(a.concat(n).sort((x,y)=>x-y));
 return f;
});
for(let n=M+1;n<LIMIT;n++){
 for(let i=0;i<A.length;i++){
  const children=adjacent[i], a=A[i], f=F[i];let win=1;
  for(const x of a)if(f[n-x]){win=0;break;}
  if(win)for(const j of children)if(F[j][n]){win=0;break;}
  f[n]=win;
 }
}
const out=early.map(x=>{
 const h=roots.find(a=>!F[IX.get(key(a))][x]);
 check(h,"surviving prefix "+x);
 const i=IX.get(key(h)), internal=adjacent[i].find(j=>F[j][x]);
 if(internal!==undefined)return {x,blockingSubset:h,winningChild:A[internal].concat(x)};
 const a=h.find(v=>F[i][x-v]);check(a,"missing winning move");
 return {x,blockingSubset:h,winningChild:h.concat(x-a)};
});
const result={seed:D,rows:A.length,exactBootstrap:memo.size,lastColumn:LIMIT-1,
   necessaryPrefix:early,blockers:out,elapsedMilliseconds:Date.now()-clock};
globalThis.auditLine=JSON.stringify(result,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
