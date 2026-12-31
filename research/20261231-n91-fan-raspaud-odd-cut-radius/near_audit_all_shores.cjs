"use strict";
const assert=require("node:assert/strict");
// Independent construction + all subsets of the 22-vertex h=5 graph.
const h=5, n=4*h+2, z=[[],[],[]], E=[],P=[],Q=[];
for(let i=0;i<n;i++)z[i<h+2?0:i<2*h+2?1:2].push(i);
const [B,D,W]=z;
for(const c of z)for(const [i,u] of c.entries())E.push([u,c[(i+1)%c.length],2,0]);
function addP(u,v,q){P.push(E.length);if(q)Q.push(E.length);E.push([u,v,1,q]);}
addP(B[0],D[0],1);
for(let i=0;i<h+1;i++)addP(B[i+1],W[i],1);
for(let i=0;i<h-1;i++)addP(D[i+1],W[h+1+i],0);
for(const c of [D.slice(1),W.slice(h+1)])for(let i=0;i<c.length;i+=2){
  const p=E.findIndex(([u,v])=>u===c[i]&&v===c[i+1]);
  assert.ok(p>=0);Q.push(p);E[p][3]=1;
}
assert.deepEqual(Q.flatMap(i=>E[i].slice(0,2)).sort((a,b)=>a-b),Array.from({length:n},(_,i)=>i));
assert.deepEqual(P.flatMap(i=>E[i].slice(0,2)).sort((a,b)=>a-b),Array.from({length:n},(_,i)=>i));
const use=E.map(([u,v,w,q])=>[1<<u,1<<v,w,q,Bar(w)]);
function Bar(w){return w===1?1:0;}
const odd=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return 0x6996>>>(x&15)&1;};
let tight=0, min=Infinity, pCuts=0, only=[];
for(let b=1;b<1<<(n-1);b++){
  if(!odd(b))continue;
  let w=0,q=0,p=0,c=0;
  for(const [su,sv,wt,qt,pt] of use)if(Boolean(b&su)!==Boolean(b&sv)){
    w+=wt;q+=qt;p+=pt;c+=1-pt;
  }
  assert.ok(w>=h);
  if(c===0){pCuts++;min=Math.min(min,p);only.push(p);}
  if(w===h){tight++;assert.equal(q,1);}
}
assert.equal(min,5);assert.equal(pCuts,2);assert.equal(tight,24);
assert.deepEqual(only.sort((a,b)=>a-b),[5,7]);
const F=P.filter(i=>Q.includes(i));
assert.equal(F.length,7);
const oneSide=new Set(B);
assert.deepEqual(E.flatMap(([u,v],i)=>oneSide.has(u)!==oneSide.has(v)?[i]:[]),F);
console.log("PASS: all "+(1<<(n-2))+" odd shores up to complement, minimum capacity="+min+
  ", tight cuts="+tight+", pure odd cuts="+pCuts+", Q extends none across its size-7 whole cut.");
