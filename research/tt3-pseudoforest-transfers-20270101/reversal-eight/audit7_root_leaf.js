#!/usr/bin/env node
'use strict';
// Order-nine TT3 packings whose leave is a spanning 2-factor (a Hamiltonian cycle if possible).
const assert=require('node:assert/strict');
const L=Array.from({length:10},(_,n)=>Array.from({length:n},(_,i)=>i));
const EP=L.map(V=>V.flatMap(a=>V.slice(a+1).map(b=>[a,b])));
const POW=Array.from({length:40},(_,i)=>2**i);
const P=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24};
const idx=x=>31-Math.clz32(x);
const known=[1,1,1,2,4,12,56,456,6880,191536];
function decode(n,code){
 const rows=new Uint16Array(n), pairs=EP[n];
 for(let j=0;j<pairs.length;j++){
   const [u,v]=pairs[j];
   if(Math.floor(code/POW[j])%2)rows[u]|=1<<v;else rows[v]|=1<<u;
 }
 return rows;
}
function canon(t){
 const n=t.length,pairs=EP[n], D=n+1, buckets=new Array(n).fill(0);
 for(const v of L[n])buckets[P(t[v])]|=1<<v;
 function refine(v){
   while(true){
     const h=[];
     for(const q of v){
       if(!(q&(q-1))){h.push(q);continue;}
       const z=new Map();
       for(let b=q;b;b&=b-1){
         const w=b&-b, a=idx(w);let k=0;
         for(const r of v)k=k*D+P(t[a]&r);
         z.set(k,(z.get(k)||0)|w);
       }
       for(const k of Array.from(z.keys()).sort((a,b)=>a-b))h.push(z.get(k));
     }
     if(h.length===v.length)return h;
     v=h;
   }
 }
 let best=Infinity;
 function f(part){
   part=refine(part);
   if(part.length===n){
      const w=part.map(idx);
      let u=0;
      for(let j=0;j<pairs.length;j++){const [a,b]=pairs[j];if(t[w[a]]&(1<<w[b]))u+=POW[j];}
      if(u<best)best=u;
      return;
   }
   let loc=-1,c=n+1;
   for(let j=0;j<part.length;j++){
     const m=part[j],d=P(m);
     if(d>1&&d<c){loc=j;c=d;}
   }
   for(let T=part[loc];T;T&=T-1){
      const q=T&-T;
      f(part.slice(0,loc).concat([q,part[loc]^q],part.slice(loc+1)));
   }
 }
 f(buckets.filter(x=>x));
 return best;
}
function next(n,D){
 const out=new Set();
 for(const u of D){
   const row=decode(n,u);
   for(let x=0;x<(1<<n);x++){
      const g=new Uint16Array(n+1);
      g[n]=x;
      for(let j=0;j<n;j++)g[j]=row[j]|(((x>>j&1)^1)<<n);
      out.add(canon(g));
   }
 }
 return out;
}

const fs=require('node:fs'),n=7,E=EP[7],I=Array.from({length:n},()=>Array(n).fill(-1)), ALL=(1<<21)-1;
let D=new Set([0]);
for(let k=1;k<n;k++){D=next(k,D);assert.equal(D.size,known[k+1]);}
for(let i=0;i<21;i++)I[E[i][0]][E[i][1]]=I[E[i][1]][E[i][0]]=i;
const T=[];
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)
  T.push([i,j,k,(1<<I[i][j])|(1<<I[i][k])|(1<<I[j][k])]);
const records=[];let visits=0, finalTwo=0,finalOne=0,finalZero=0;
for(const code of Array.from(D).sort((x,y)=>x-y)){
 const g=decode(n,code),inm=Array(n).fill(0);
 E.forEach(([a,b],i)=>{inm[(g[a]>>b&1)?b:a]|=1<<i;});
 const tri=T.filter(([a,b,c])=>[g[a]&(1<<b|1<<c),g[b]&(1<<a|1<<c),g[c]&(1<<a|1<<b)].some(t=>P(t)===2));
 const best=Array(n).fill(7), paths=Array(n), path=[];
 function dfs(pos,mask){
   visits++;
   if(path.length===5){
     const X=ALL^mask;
     for(let v=0;v<n;v++){const d=P(X&inm[v]);if(d<best[v]){best[v]=d;paths[v]=path.map(t=>t.slice(0,3));}}
     return best.every(x=>x<=1);
   }
   for(let j=pos;j+(4-path.length)<tri.length;j++){
     const tt=tri[j];if(tt[3]&mask)continue;
     path.push(tt);
     if(dfs(j+1,mask|tt[3]))return true;
     path.pop();
   }
   return false;
 }
 dfs(0,0);
 assert(best.every(x=>x<=2),[code,best]);
 finalTwo+=best.length;finalOne+=best.filter(x=>x<=1).length;finalZero+=best.filter(x=>x===0).length;
 records.push([code, paths.map(L=>L.map(t=>t.join('')).join('')),best]);
}
fs.writeFileSync(__dirname+'/rooted7-inleave-fixtures.json',JSON.stringify(records)+'\n');
console.log('n7_classes',D.size,'rooted_orders',finalTwo,'inleave_le1',finalOne,'observed_zero',finalZero,'packing_calls',visits);
