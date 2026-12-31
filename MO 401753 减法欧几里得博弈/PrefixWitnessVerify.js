/* Independent memoized witness verifier for the ten small survivors. Node.js >=18. */
"use strict";
const started=Date.now(), verify=(p,s)=>{if(!p)throw Error(s);};
function edges(a){
 const q=new Map();
 for(let l=0;l<a.length;l++)for(let r=l+1;r<a.length;r++){
   const b=a.filter((_,i)=>i!==r);
   const d=a[r]-a[l];if(d)b.push(d);
   b.sort((x,y)=>x-y);q.set(b.join(","),b);
 }
 return [...q.values()];
}
const init=new Map();let bootstrap=0,sumVisits=0;
function direct(A){
 const k=A.join(",");
 if(init.has(k))return init.get(k);
 const p=edges(A).every(B=>!direct(B));init.set(k,p);bootstrap++;return p;
}
function rowOracle(){
 const rows=new Map();
 function row(A){
  const key=A.join(",");
  if(rows.has(key))return rows.get(key);
  const vals=new Uint8Array(1025), amax=A.at(-1);
  const kids=edges(A).map(row);
  const entry={A,vals,amax,kids};rows.set(key,entry);return entry;
 }
 function f(R,n){
  const a=R.vals[n];
  if(a)return a===1;
  let p;
  if(n<=R.amax){
   const z=n?R.A.concat(n).sort((x,y)=>x-y):R.A;
   p=direct(z);
  }else {
   p=R.kids.every(K=>!f(K,n)) && R.A.every(a=>!f(R,n-a));
  }
  R.vals[n]=p?1:2;sumVisits++;return p;
 }
 return {row,f,rows};
}
const cases=[{"x":256,"blockingSubset":[1,4,16,32],"winningChild":[1,4,16,32,255]},{"x":320,"blockingSubset":[1,4,16,32],"winningChild":[1,4,16,31,320]},{"x":384,"blockingSubset":[1,2,4,8,32],"winningChild":[1,2,4,8,31,384]},{"x":448,"blockingSubset":[1,4,16,32],"winningChild":[1,4,16,32,432]},{"x":512,"blockingSubset":[1,2,4,16,32],"winningChild":[1,2,4,16,28,512]},{"x":704,"blockingSubset":[1,2,4,8,32],"winningChild":[1,2,4,7,32,704]},{"x":832,"blockingSubset":[1,2,4,8,32],"winningChild":[1,2,4,8,32,800]},{"x":896,"blockingSubset":[1,2,4,8,32],"winningChild":[1,2,4,8,32,864]},{"x":960,"blockingSubset":[1,2,16,32],"winningChild":[1,2,16,32,958]},{"x":1024,"blockingSubset":[1,2,8,32],"winningChild":[1,2,8,32,1022]}];
const V=rowOracle(),ans=[];
for(const E of cases){
 const x=E.x, A=E.blockingSubset, B=E.winningChild.slice().sort((a,b)=>a-b);
 verify(edges(A.concat(x)).some(C=>C.join(",")===B.join(",")),"alleged move illegal "+x);
 verify(!V.f(V.row(A),x),"parent does not lose P status "+x);
 const top=B.pop();
 verify(V.f(V.row(B),top),"child not P "+x);
 ans.push(x);
}
const out={cases:ans,exactBootstrap:bootstrap,rows:V.rows.size,memoizedValues:sumVisits,milliseconds:Date.now()-started};
globalThis.auditLine=JSON.stringify(out,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
