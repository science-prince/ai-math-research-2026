#!/usr/bin/env node
"use strict";
// Independent scalar breadth-first modular replay of the small certified grids.
const assert=require("node:assert/strict");
const L=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,6983776800];
const prime=n=>{if(n<2)return false;for(let b=2;b*b<=n;b++)if(n%b===0)return false;return true;};
const groups=L.map(()=>[]), images=new Map();
for(let ell=5;ell<=5000;ell++)if(prime(ell)){
 const k=L.findIndex(m=>m%(ell-1)===0);
 if(k<0)continue;
 const a=new Set();
 for(let b=0;b<ell;b++)a.add(((b*b%ell*b%ell)-b+ell)%ell);
 groups[k].push(ell);images.set(ell,a);
}
assert.equal(groups.flat().length,139);
function exponent(a,e,l) {
 let r=1;
 while(e>0){if(e%2===1)r=r*a%l;a=a*a%l;e=Math.floor(e/2);}
 return r;
}
function solve(q){
 let D=6, states=[2,4], i=0;
 for(;i<L.length;i++){
  const R=L[i], out=[];assert.equal(R%D,0);
  for(const e of states)for(let f=e;f<R;f+=D) {
    if(groups[i].every(l=>q%l===0||images.get(l).has((exponent(q%l,f%(l-1),l)+l-q%l)%l)))out.push(f);
  }
  states=out;D=R;
  if(!states.length)break;
 }
 return [states.length,i];
}
function run(J,w){
 let np=0,composite=0,residual=0;const stage=Array(L.length).fill(0);
 for(let j=0;j<w;j++){
  const q=25+24*(J+j);
  if(!prime(q)){composite++;continue;}
  np++;const [n,i]=solve(q);residual+=n;stage[i]++;
 }
 assert.equal(residual,0);assert.equal(np+composite,w);
 const d={J,w,first:25+24*J,last:25+24*(J+w-1),prime:np,composite,residual,lastActiveStage:stage.reduce((a,n,i)=>n?i:a,0),firstEmptyStage:stage};
 console.log(JSON.stringify(d));return d;
}
const a=run(0,128),b=run(128,128),c=run(256,256);
assert.equal(b.first,a.last+24);assert.equal(c.first,b.last+24);assert.equal(a.w+b.w+c.w,512);
console.log(JSON.stringify({combinedSlots:a.w+b.w+c.w,prime:a.prime+b.prime+c.prime,composite:a.composite+b.composite+c.composite,residual:a.residual+b.residual+c.residual,last:c.last,next:c.last+24}));
