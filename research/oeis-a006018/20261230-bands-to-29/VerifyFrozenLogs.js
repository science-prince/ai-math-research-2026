"use strict";
const fs=require("node:fs");
const assert=require("node:assert/strict");
const read=f=>fs.readFileSync(f,"utf8");
const expected=JSON.parse(read("BandNextNormalized.json"));
for(const mode of ["Ring","Direct"]){
  const actual=read("BandNext"+mode+".log").split(/\n/).filter(l=>l.startsWith("{"))
    .map(l=>JSON.parse(l)).map(({elapsed,method,...record})=>record);
  assert.deepEqual(actual,expected);
}
assert.equal(expected.length,7);
for(const r of expected.slice(4)) {
  assert(r.k>=27&&r.k<=29);
  assert.equal(r.strip[1]-r.strip[0]+1,12*r.k-3);
  assert.equal(r.sevenViolations,0);
}
console.log("Both complete logs agree with all seven normalized records; k=27–29 have exact required strip lengths.");
