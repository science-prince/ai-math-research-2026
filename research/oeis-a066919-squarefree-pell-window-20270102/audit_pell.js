#!/usr/bin/env node
'use strict';
// BigInt certificate for the period and the inductive descent's exact integer matrix.
const assert=require('node:assert/strict');
let x=0n,y=2n;const samples=[];
for(let k=0;k<2048;k++){
  assert.equal(y*y-13n*x*x,4n);
  assert.equal(y%4n,[2n,3n,3n][k%3]);
  if(k<8) samples.push([String(x),String(y)]);
  const X=(11n*x+3n*y)/2n;
  const Y=(39n*x+11n*y)/2n;
  assert.equal(2n*X,11n*x+3n*y);
  assert.equal(2n*Y,39n*x+11n*y);
  assert.equal((11n*X-3n*Y)/2n,x);
  assert.equal((11n*Y-39n*X)/2n,y);
  assert(X>x&&Y>y);
  [x,y]=[X,Y];
}
console.log(JSON.stringify({forward_and_back:2048,cycle:[2,3,3],samples}));
