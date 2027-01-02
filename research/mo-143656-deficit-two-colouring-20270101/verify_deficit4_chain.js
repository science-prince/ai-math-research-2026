"use strict";
const assert = require("node:assert/strict");
const W = require("./deficit4_fixture.json");
const key = (x) => x.join(",");
const L = key(W.left), R = key(W.right);
// Reconstruct from a local 4-block recipe, then apply the exact three switches.
const all = new Map();
for (let q=0; q<4; ++q) {
  for (let a=0; a<4; ++a) for (let b=0; b<4; ++b) for (let c=0; c<4; ++c) {
    const P=[a,b,c], z=P.filter(x=>x===0).length;
    if ((z===2 && P.some(x=>x===1 || x===2)) ||
        (z===0 && (c===1+(a+b+1)%3 || (a===3 && b===3 && c===3)))) {
      const t=P.map(x=>x+4*q);
      all.set(key(t),t);
    }
  }
}
const lex=(x,y)=>x[0]-y[0] || x[1]-y[1] || x[2]-y[2];
function swap(F,a,b,d) {
  assert(F.has(key(a)) && F.has(key(b)) && a.every(x=>x%4) && b.every(x=>x%4));
  const u=a.slice(),v=b.slice(); [u[d],v[d]]=[v[d],u[d]];
  assert(key(u)!==key(v) && !F.has(key(u)) && !F.has(key(v)));
  F.delete(key(a)); F.delete(key(b)); F.set(key(u),u); F.set(key(v),v);
}
for (const [a,b,d] of W.switches) swap(all,a,b,d);
const E=[...all.values()].sort(lex), colors=new Map(E.map((t,i)=>[key(t),W.colors[i]]));
assert.equal(E.length,64);
for (const [M,c] of [[W.M,4],[W.N,5]]) {
  assert.equal(M.length,14);
  assert.deepEqual(E.map((t,i)=>i).filter(i=>W.colors[i]===c),M);
  for (let j=0;j<3;++j) assert.equal(new Set(M.map(i=>E[i][j])).size,14);
}
assert.equal(colors.get(L),colors.get(R));
assert(colors.get(L)<4);
// Independent exact search: choose the skipped label first, then dynamically
// choose the remaining row with the smallest live list and apply a Hall test.
const pool=Array.from({length:16},()=>[]);
for (const [a,b,c] of E) {
  const s=key([a,b,c]), z=s===L?16:s===R?17:c;
  pool[a].push([1<<b,1<<z]);
}
let nodes=0;
function pop(m) { let t=0; for (;m;m&=m-1) ++t; return t; }
function dfs(mask,bm,cm) {
  ++nodes;
  if (!mask) return true;
  let r=-1,Q=[],u=0,v=0;
  for (let j=15;j>=0;--j) if ((mask>>j)&1) {
    const q=pool[j].filter(([x,y])=>!(x&bm || y&cm));
    if (!q.length) return false;
    if (r<0 || q.length<Q.length) {r=j;Q=q;}
    for (const [x,y] of q) {u|=x;v|=y;}
  }
  if (Math.min(pop(u),pop(v))<pop(mask)) return false;
  return Q.some(([x,y])=>dfs(mask^(1<<r),bm|x,cm|y));
}
for (let i=0;i<16;++i) assert.equal(dfs(65535^(1<<i),0,0),false);
console.log("relaxed 15-row UNSAT; independently enumerated",nodes,"MRV/Hall nodes");
const U=new Set(W.M.concat(W.N));
const knownMask=E.reduce((m,_,i)=>W.M.includes(i)?m|1<<E[i][0]:m,0);
assert.equal(pop(knownMask),14);
assert.equal(dfs(knownMask,0,0),true);
const shift=(e,i)=>e.map(x=>x+16*i);
function check(F,C,t) {
  const d=Array.from({length:3},()=>new Map());
  const col=Array.from({length:3},()=>new Set());
  const h=[...F.values()];
  for (let i=0;i<h.length;++i) {
    const c=C.get(key(h[i]));
    assert(Number.isInteger(c) && c>=0 && c<6);
    for (let j=0;j<3;++j) {
      const x=h[i][j], k=x*6+c;
      assert(!col[j].has(k));col[j].add(k);
      if (!d[j].has(x)) d[j].set(x,[]);
      d[j].get(x).push(i);
    }
  }
  assert.equal(F.size,64*t);
  for (let j=0;j<3;++j) {
    assert.equal(d[j].size,16*t);
    assert([...d[j].values()].every(a=>a.length===4));
  }
  const seen=new Set([0]),q=[0];
  for (let p=0;p<q.length;++p) {
    for (let j=0;j<3;++j) for (const y of d[j].get(h[q[p]][j])) {
      if (!seen.has(y)) {seen.add(y);q.push(y);}
    }
  }
  assert.equal(seen.size,h.length);
  const D=[...C.entries()].filter(([s,c])=>F.has(s) && c<4);
  const res=new Set(D.map(([s])=>s));
  const hi=[];
  const tag=new Map();
  for (let j=0;j<3;++j) for (const f of d[j].values()) {
    const v=f.filter(k=>res.has(key(h[k])));
    if (v.length>=3) hi.push(v);
  }
  const parent=Array.from({length:h.length},(_,i)=>i);
  const find=(i)=>parent[i]===i?i:(parent[i]=find(parent[i]));
  for (const H of hi) for (const v of H) {parent[find(v)]=find(H[0]);tag.set(v,1);}
  const sizes=new Map();
  for (const i of tag.keys()) sizes.set(find(i),(sizes.get(find(i))||0)+1);
  assert.equal(sizes.size,7*t); assert([...sizes.values()].every(x=>x<=4));
  for (const i of tag.keys()) {
    const exterior=new Set();
    for (let j=0;j<3;++j) for (const k of d[j].get(h[i][j])) {
      if (tag.has(k) && find(i)!==find(k)) exterior.add(k);
    }
    assert(exterior.size<=2);
  }
  for (const c of [4,5]) assert.equal([...F.keys()].filter(s=>C.get(s)===c).length,14*t);
}
for (const t of [1,2,5,9,13,21,34]) {
  const F=new Map(),C=new Map();
  for (let i=0;i<t;++i) for (const e of E) {
    const u=shift(e,i); F.set(key(u),u);C.set(key(u),colors.get(key(e)));
  }
  for (let i=0;i<t-1;++i) {
    const a=shift(W.right,i),b=shift(W.left,i+1);
    const c=C.get(key(a)); assert(c<4 && c===C.get(key(b)));
    const X=[a[0],a[1],b[2]],Y=[b[0],b[1],a[2]];
    swap(F,a,b,2);C.delete(key(a));C.delete(key(b));C.set(key(X),c);C.set(key(Y),c);
  }
  check(F,C,t);
  console.log("independent connected chain",t,"blocks",F.size,"triples, defect",4*t,"and literal six-colouring");
}
