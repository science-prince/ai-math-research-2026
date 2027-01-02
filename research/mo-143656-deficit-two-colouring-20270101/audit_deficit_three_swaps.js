#!/usr/bin/env node
'use strict';
// Local replay of a maximum-pair swap on each pair of disjoint mate sockets.
const assert=require('node:assert/strict');
const choices=[1,2,3,4,5], pairs=choices.flatMap(x=>choices.filter(y=>x!==y).map(y=>[x,y]));
const marks=choices.flatMap(x=>choices.filter(y=>x<y).map(y=>[x,y]));
let models=0, admissible=0, exactSwaps=0, singleHit=0, bothExact=0;
for(const A of choices) for(const B of marks)
for(const a of pairs) for(const b of pairs) for(const fixedB of pairs){
  ++models;
  const Mmiss=[new Set([0,A]),new Set(B),new Set([3,4])];
  const single=(H)=>H.reduce((k,v,i)=>k+Number(Mmiss[i].has(v)),0);
  assert.equal(single([0,0,0]),1);
  const f=[[a[0],b[0],1],[a[1],b[1],2]];
  const candidates=f.map(([x,y])=>[x,y,0]);
  if(candidates.some(t=>single(t)<1)) continue; // would contradict secondary optimum
  ++admissible;
  const untouched=[[0,fixedB[0],0],[0,fixedB[1],0]];
  let successful=0;
  for(const H of candidates){
    if(single(H)!==1) continue;
    ++successful; ++exactSwaps;
    const hit=untouched.filter(edge=>edge.filter((v,i)=>v===H[i]).length===1);
    assert(hit.length>=1);
    singleHit+=hit.length;
  }
  assert(successful>0);
  bothExact+=Number(successful===2);
}
assert(admissible>0 && bothExact>0 && bothExact<admissible);
console.log(JSON.stringify({models,admissible,exactSwaps,singleHit,bothExact}));
