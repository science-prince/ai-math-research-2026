#!/usr/bin/env node
'use strict';
// Recreate the archived production's exact in-memory literal certificates without
// changing the production process or re-running its stripes.
const fs=require("node:fs"), vm=require("node:vm");
const path=require("node:path");
const target=path.join(__dirname,"audit_strong9.js");
const source=fs.readFileSync(target,"utf8");
const split=source.indexOf("const racks=strongNine();");
if(split===-1)throw new Error("expected immutable production source marker");
const args=process.argv.slice(2);
const chosen=args.length?args:[
"1:0","1:127","1:1023","1:4799","1:4800","1:8999","1:9599",
"1:10500","1:11999","1:14399","2:630","2:1890","2:4410","2:11971",
"2:19532","2:25832","2:40954","2:44734","3:75","4:0","4:14"];
const trace=String.raw`
const racks=strongNine();
const visited=new Set();
for(const arg of chosen){
 const [k,n]=arg.split(":").map(Number);
 assert(k>=1&&k<=4&&n>=0&&n<racks[k].length);
 const code=racks[k][n];
 assert(!visited.has(code));visited.add(code);
 const query=runAll(code,6500,20160,true);
 assert(query.passed);
 console.log(JSON.stringify({...query,stratum:k,index:n}));
}`;
vm.runInNewContext(source.slice(0,split)+trace,{console,require,chosen,process:{argv:[]}}, {filename:target});

