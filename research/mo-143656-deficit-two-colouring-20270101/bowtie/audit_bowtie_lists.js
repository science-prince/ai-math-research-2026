// Independent bit propagation and coordinate audit for the local bowtie lemma.
'use strict';
const assert = require('node:assert/strict');
const card = n => (n&1)+((n>>1)&1)+((n>>2)&1)+((n>>3)&1);
const L=[...Array(16).keys()];
function propagate(live,next) {
  if (!live) return 0;
  return (live & (live-1)) ? next : next & ~live;
}
function pathAllows(word,center) {
  const ok=15^(1<<center);
  let x=word[0]&ok;
  for (let j=1;j<4;j++) x=propagate(x,word[j]&ok);
  return x!==0;
}
function cycleAllows(word,center) {
  const ok=15^(1<<center);
  for (let v=1;v<16;v<<=1) if(v&word[0]&ok) {
    let x=v;
    for(let j=1;j<4;j++) x=propagate(x,word[j]&ok);
    if(x&~v) return true;
  }
  return false;
}
let paths=0, cycles=0, noLight=0, light1=0, light2=0;
for(const a of L) if(card(a)>=2) for(const b of L) if(card(b)>=3)
 for(const c of L) if(card(c)>=3) for(const d of L) if(card(d)>=2) {
  const word=[a,b,c,d];
  let bad=0;
  for(let col=0;col<4;col++) if(!pathAllows(word,col)) bad |= 1<<col;
  assert(card(bad)<=2);
  if(bad) assert(card(a)===2 && card(d)===2 && (bad&(a&d))===bad);
  paths++;
  if(card(a)>=3&&card(d)>=3) for(let col=0;col<4;col++) {
   assert(cycleAllows(word,col)); cycles++;
  }
 }
for(let bits=0;bits<65536;bits++) {
 const x=Array.from({length:8},(_,i)=>1+(bits>>(2*i)&3));
 const ar=[[0,x[0],x[1]],[0,x[2],x[3]]];
 const br=[[x[4],0,x[5]],[x[6],0,x[7]]];
 const same=(a,b)=>a.filter((q,i)=>q===b[i]).length;
 if(same(ar[0],ar[1])!==1||same(br[0],br[1])!==1) continue;
 const m=ar.flatMap(a=>br.map(b=>same(a,b)));
 assert(m.every(c=>c>=0&&c<=1));
 assert(m[0]+m[1]<=1&&m[2]+m[3]<=1&&m[0]+m[2]<=1&&m[1]+m[3]<=1);
 const n=m.reduce((a,b)=>a+b,0);
 if(n===0)noLight++;else if(n===1)light1++;else if(n===2)light2++;else assert.fail();
}
console.log('EXIT0 paths',paths,'cycle-colours',cycles,'coordinate models',noLight+light1+light2,'internal light sizes',noLight,light1,light2);
