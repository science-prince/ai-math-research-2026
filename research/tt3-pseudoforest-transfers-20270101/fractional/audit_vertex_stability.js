#!/usr/bin/env node
'use strict';
// Exact scaled-integer check of the constructive near-extremal vertex-deletion theorem.
// Standard Node only. Every weight constraint and output orientation is checked directly.
const assert=require('node:assert/strict');
const Q=24;
let seed=0x723148ca;
function rnd(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0; return (seed>>>10)%m;}
function verify(A,X){
 const n=A.length, ids=Array.from({length:n},(_,j)=>j), buds=[], q=Math.floor(n/3);
 const h=m=>Math.floor(m*m/3)*Q;
 let delta=h(n), spent=0, e0;
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++){
   assert.equal(A[u][v]+A[v][u],1);assert.equal(X[u][v],X[v][u]);
   assert(X[u][v]>=0&&X[u][v]<=Q);
   delta-=X[u][v];
   for(let w=v+1;w<n;w++){
     if(!((A[u][v]===A[v][w])&&(A[v][w]===A[w][u])))
       assert(X[u][v]+X[v][w]+X[w][u]<=2*Q);
   }
 }
 assert(delta>=0);
 let remain=ids.slice();
 while(remain.length>=3){
   let best=-1, S;
   for(let i=0;i<remain.length;i++)for(let j=i+1;j<remain.length;j++)for(let k=j+1;k<remain.length;k++){
     const u=remain[i],v=remain[j],w=remain[k], val=X[u][v]+X[v][w]+X[w][u];
     if(val>best){S=[u,v,w];best=val;}
   }
   // Check every outside-vertex contribution before trusting the deficit account.
   remain=remain.filter(w=>!S.includes(w));
   const eps=3*Q-best, d=remain.map(w=>[w,2*Q-S.reduce((z,v)=>z+X[w][v],0)]);
   assert(eps>=0 && d.every(([w,r])=>r>=0));
   spent+=eps+d.reduce((z,[_w,l])=>z+l,0);buds.push([S,eps,d]);
   if(e0===undefined)e0=eps;
 }
 assert.equal(buds.length,q);
 const dt=h(remain.length)-(remain.length===2?X[remain[0]][remain[1]]:0);
 assert.equal(delta,spent+dt); assert(dt>=0);
 const removed=new Set(), owner=new Map();
 for(const [S] of buds)for(const u of S)owner.set(u,S);
 const mark=u=>{for(const v of (owner.get(u)??[u]))removed.add(v);};
 if(e0>=Q/6){for(const [S] of buds)mark(S[0]);}
 else if(buds.length){
   const twiceT=Q/2-e0;
   for(const [S,eps,d] of buds){
     if(2*eps>=twiceT)mark(S[0]);
     for(const [w,v] of d)if(2*v>=twiceT)mark(w);
   }
   if(remain.length===2&&dt>=twiceT)remain.forEach(mark);
   assert(removed.size*twiceT<=6*(delta-e0));
 }
 assert(removed.size*Q<=18*delta);
 const left=ids.filter(u=>!removed.has(u));
 if(left.length>2){
   const anchor=buds[0][0].slice();
   if(!A[anchor[0]][anchor[1]])[anchor[1],anchor[2]]=[anchor[2],anchor[1]];
   assert(A[anchor[0]][anchor[1]]&&A[anchor[1]][anchor[2]]&&A[anchor[2]][anchor[0]]);
   const classes=anchor.map(a=>[a]);
   for(const u of left)if(!anchor.includes(u)){
     const good=classes.map((_g,i)=>i).filter(i=>A[u][anchor[(i+1)%3]]&&A[anchor[(i+2)%3]][u]);
     assert.equal(good.length,1);classes[good[0]].push(u);
   }
   const sizes=classes.map(g=>g.length);
   assert(Math.max(...sizes)-Math.min(...sizes)<=1);
   for(let i=0;i<3;i++)for(const a of classes[i])for(const b of classes[(i+1)%3])assert(A[a][b]);
 }
 return [delta,removed.size,left.length];
}
const tests={cyclic:0,weightDamaged:0,reversed:0,uniform:0,retainedWithNonzeroDeficit:0,
             totalDeleted:0,largestOrder:0,largestRemoved:0};
function trial(n,kind,change){
 const A=Array.from({length:n},()=>Array(n).fill(0));
 const W=Array.from({length:n},()=>Array(n).fill(0));
 const cross=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   const same=(j-i)%3===0;
   const ij=(same||kind==='uniform')?rnd(2):Number((j-i)%3===1);
   A[i][j]=ij;A[j][i]=1-ij;
   W[i][j]=W[j][i]=kind==='uniform'?16:(same?0:Q);
   if(!same)cross.push([i,j]);
 }
 for(let i=0;i<change;i++){
   const j=i+rnd(cross.length-i); [cross[i],cross[j]]=[cross[j],cross[i]];
   const [a,b]=cross[i];
   if(kind==='reversed'){[A[a][b],A[b][a]]=[A[b][a],A[a][b]];W[a][b]=W[b][a]=0;}
   if(kind==='weightDamaged') W[a][b]=W[b][a]=Q-(1+rnd(9));
 }
 const [d,k,left]=verify(A,W);
 tests[kind]++; tests.totalDeleted+=k;tests.largestOrder=Math.max(tests.largestOrder,n);
 tests.largestRemoved=Math.max(tests.largestRemoved,k);
 if(d>0&&left>=3)tests.retainedWithNonzeroDeficit++;
}
for(const n of [3,4,5,6,8,9,12,15,18,24,30,33,40,52,64,80,96]){
 trial(n,'cyclic',0);trial(n,'uniform',0);
 for(let k=1;k<=Math.min(5,Math.floor(n/2));k++){trial(n,'weightDamaged',k);trial(n,'reversed',k);}
}
console.log(JSON.stringify(tests));
