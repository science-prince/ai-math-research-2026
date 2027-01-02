#!/usr/bin/env node
'use strict';
const fs=require("node:fs"),vm=require("node:vm"),path=require("node:path");
const f=(fs.existsSync(path.join(__dirname,"audit_strong9.js")) ? path.join(__dirname,"audit_strong9.js") : path.join(__dirname,"..","audit_strong9.js"));
const code=fs.readFileSync(f,"utf8"), k=code.indexOf("const n=9, E=EP[n]");
if(k<0)throw new Error("expected canonical-generator boundary");
const top=Number(process.argv[2]??7);
vm.runInNewContext(code.slice(0,k)+String.raw`
let D=new Set([0]);
for(let n=1;n<=top;n++){
 if(n>1) D=next(n-1,D);
 assert.equal(D.size,known[n]);
 console.log(JSON.stringify([n,[...D].sort((a,b)=>a-b)]));
}
`,{require,console,top}, {filename:f});
