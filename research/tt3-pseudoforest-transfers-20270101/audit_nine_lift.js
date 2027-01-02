#!/usr/bin/env node
'use strict';
const A=require('node:assert/strict');
const {decode,search,nineEdges}=require('./audit_nine_leaves.js');
const {graph,audit,internal,rng,target,seeded}=require('./audit_constructive.js');
function lift(base,m,seed){
 const pack=search(base,true);A.ok(pack.ok);
 const rows=decode(9,base), {G,V}=graph(Array(9).fill(m),seed,false);
 const P=[],used=new Set(),cap=(a,b)=>10*Math.min(a,b)+Math.max(a,b);
 for(const [a,b] of nineEdges)for(const u of V[a])for(const v of V[b]){G[u][v]=(rows[a]>>b)&1;G[v][u]=G[u][v]^1;}
 for(const [a,b,c] of pack.pack){
    for(const [u,v] of [[a,b],[a,c],[b,c]])used.add(cap(u,v));
    for(const x of rng(m))for(const y of rng(m))P.push([V[a][x],V[b][y],V[c][(x+y)%m]]);
 }
 const adj=rng(9).map(()=>[]);
 for(const [a,b] of nineEdges)if(!used.has(cap(a,b))){adj[a].push(b);adj[b].push(a);}
 const W=[0];
 while(W.length<9){
   const z=W.at(-1),p=W.at(-2);
   const x=adj[z].find(u=>u!==p);
   A.ok(!W.includes(x));W.push(x);
 }
 for(const [i,a] of W.entries()){
   const b=W[(i+1)%9],Y=i===0&&m%2?V[b].map((_,j)=>V[b][(j+1)%m]):V[b];
   internal(P,V[a],Y);
 }
 const H=audit(G,P);
 A.equal(P.length,target(9*m));A.ok(H.pseudo);A.deepEqual(H.cc,[[9*m,9*m]]);A.deepEqual(H.cycleSizes,[m%2?9*m:9]);
 return P.length;
}
if(require.main===module||!require.main){
 let n=0,q=0;const gen=seeded(197117);
 for(let m=1;m<=18;m++)for(let j=0;j<7;j++){n++;q+=lift(gen()+2**32*(gen()&15),m,gen());}
 console.log(JSON.stringify({liftedNine:n,liftedNineTriples:q}));
}
