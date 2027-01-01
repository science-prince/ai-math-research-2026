#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const edge=(a,b)=>a<b?a*16+b:b*16+a, pop=n=>n.toString(2).replaceAll('0','').length;
function profiles(n){
  let a=new Array(1<<n).fill(0), out=[];
  function rec(m){
    if(m===a.length){out.push(a.slice());return}
    let lo=0,hi=n;
    for(let j=0;j<n;j++)if(m&(1<<j)){lo=Math.max(lo,a[m^(1<<j)]);hi=Math.min(hi,a[m^(1<<j)]+1)}
    for(let x=lo;x<=hi;x++){a[m]=x;rec(m+1)}
  }
  rec(1);return out;
}
function profileFormula(f,g,n){
  let q=1<<n,p=0,numeric=2*n;
  for(let m=0;m<q;m++){
    p=Math.max(p,f[m]+g[(q-1)^m]);
    numeric=Math.min(numeric,n-pop(m)+2*(f[m]+g[m]));
  }
  return [p,numeric];
}
for(let n=1;n<=4;n++){
  let rows=profiles(n),fail=[];
  for(let i=0;i<rows.length;i++)for(let j=0;j<=i;j++){
    let [p,numeric]=profileFormula(rows[i],rows[j],n);
    if(numeric>2*p)fail.push([rows[i],rows[j],p,numeric]);
  }
  assert.equal(fail.length,[0,0,0,1,84][n]);
  if(n===3)assert.deepEqual(fail[0],[[0,1,1,1,1,1,1,1],[0,0,0,0,0,0,0,1],1,3]);
  console.log('interface edges',n,'profiles',rows.length,'unordered profile pairs',rows.length*(rows.length+1)/2,'arithmetic-only failures',fail.length);
}
function graphTriangles(G){
  let out=[];
  for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)if(G.has(edge(a,b)))
    for(let c=b+1;c<12;c++)
      if(G.has(edge(a,c))&&G.has(edge(b,c)))out.push([edge(a,b),edge(a,c),edge(b,c)]);
  return out;
}
function exact(G){
  let T=graphTriangles(G), edgeBits=new Map();
  for(let i=0;i<T.length;i++)for(let e of T[i])
    edgeBits.set(e,(edgeBits.get(e)||0n)|(1n<<BigInt(i)));
  let opts=T.map(t=>t.map(e=>edgeBits.get(e)));
  let mask=(1n<<BigInt(T.length))-1n;
  const vc=new Map([[0n,0]]), pack=new Map([[0n,0]]);
  function first(m) {return (m&-m).toString(2).length-1}
  function minCov(m){
    if(vc.has(m))return vc.get(m);
    let val=1+Math.min(...opts[first(m)].map(o=>minCov(m&~o)));
    vc.set(m,val);return val;
  }
  function maxPack(m){
    if(pack.has(m))return pack.get(m);
    let j=first(m), ifTaken=opts[j].reduce((a,b)=>a|b,0n);
    let val=Math.max(maxPack(m&~(1n<<BigInt(j))),1+maxPack(m&~ifTaken));
    pack.set(m,val);return val;
  }
  return [maxPack(mask),minCov(mask),T.length];
}
function diff(G,B,D){
  let H=new Set(G);
  B.forEach((e,j)=>{if(D&(1<<j))H.delete(e)});
  return H;
}
let z=17681020;
function rand(n){z=(Math.imul(z,1664525)+1013904223)>>>0;return z%n}
function piece(S,B,prob){
  let H=new Set(B);
  for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)
    if((S[i]>=3||S[j]>=3)&&rand(100)<prob)H.add(edge(S[i],S[j]));
  return H;
}
function check(G,H,B){
  const I=B.length,q=1<<I;
  let left=[],right=[];
  for(let a=0;a<q;a++){
    left.push(exact(diff(G,B,(q-1)^a)));
    right.push(exact(diff(H,B,(q-1)^a)));
  }
  const a0=left[0][0],b0=right[0][0];
  let f=left.map(t=>t[0]-a0),g=right.map(t=>t[0]-b0);
  const [p,c]=profileFormula(f,g,I), actual=exact(new Set([...G,...H]));
  assert.equal(actual[0],a0+b0+p);
  assert.ok(actual[1]<=2*actual[0]);
  if(c>2*p){
    assert.equal(I,3);
    const cnt=x=>x.filter(Boolean).length;
    assert.deepEqual([cnt(f),cnt(g)].sort((a,b)=>a-b),[1,7]);
    let L=cnt(f)===7?left:right, R=cnt(f)===7?right:left;
    assert.ok(L[q-1][1]+R[0][1]<=2*actual[0]);
  }else{
    let witnessed=false;
    for(let m=0;m<q;m++)
      if(I-pop(m)+left[m][1]+right[m][1]<=2*actual[0])witnessed=true;
    assert.ok(witnessed);
  }
  return [p,c>2*p,actual[2]];
}
const all=[edge(0,1),edge(0,2),edge(1,2)], K4=new Set([...all,edge(0,3),edge(1,3),edge(2,3)]),
      K3=new Set(all);
assert.deepEqual(check(K4,K3,all),[1,true,4]);
let cases=1, exc=1, tris=4, gain={1:1};
for(let i=0;i<520;i++){
  let B=all.filter((a,j)=> i%5!==0||((i>>(j+1))&1));
  const l=piece([0,1,2,3,4,5],B,[18,38,61,83][i%4]),
        r=piece([0,1,2,6,7,8],B,[25,49,72,91][(i+1)%4]);
  const [p,e,t]=check(l,r,B);cases++;exc+=e;tris+=t;gain[p]=(gain[p]||0)+1;
}
console.log('literal glued graphs',cases,'exceptional profiles',exc,'triangles',tris,'p counts',JSON.stringify(gain));
