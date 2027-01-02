#!/usr/bin/env node
'use strict';
// Search for literal 15-packings on the same eleven-vertex tournament with
// mutually incompatible all-directed 3+3+4 leave obstructions.
const fs=require("node:fs"),vm=require("node:vm"),path=require("node:path");
const file=path.join(__dirname,"audit_strong9.js");
let source=fs.readFileSync(file,"utf8");
source=source.slice(0,source.indexOf("const racks=strongNine();"));
const mark="           return {pass:true,loops,valid,all,hasPseudo,hasConnected,certificate:checkPseudoforest(row,a,b,{j,S,c},W),witness:{j,S,c,W,k:i,shapeKind}};";
if(!source.includes(mark))throw new Error("production source marker mismatch");
const replacement=String.raw`           if(mode==="directed334"){
             const item=directedWitness(row,a,b,{j,S,c},W);
             if(item && offer(item)) return {pass:true,loops,valid,all};
             continue;
           }
`+mark;
source=source.replace(mark,replacement);
const extra=String.raw`
function directedWitness(row,a,b,item,W){
 const c=item.c;if(c.type!=="3+3+4") return null;
 const mapped=c.dir.map(([p,q])=>[p<9?W[p]:p,q<9?W[q]:q]);
 function out(p,q){if(p===9&&q===10)return 1;if(p===10&&q===9)return 0;return bitsOut(row,a,b,p,q);}
 for(const [u,v] of [[0,3],[3,6],[6,10]]){
   const d=out(...mapped[u]);
   if(mapped.slice(u,v).some(e=>out(...e)!==d))return null;
 }
 const pack=checkPseudoforest(row,a,b,item,W);
 const on=new Set(mapped.flat());
 const isolated=Array.from({length:11},(_,i)=>i).find(v=>!on.has(v));
 return {triangles:pack.full,quad:mapped.slice(6).map(([u,v])=>[u,v]),isolated};
}
function incompatible(X,Y){
 const D=[X,Y];
 if(D.some(L=>D.some(K=>K.quad.flat().includes(L.isolated)))) return true;
 const A=Array.from({length:11},()=>[]);
 for(const [u,v] of D.flatMap(z=>z.quad)){A[u].push(v);A[v].push(u);}
 const marks=Array(11).fill(-1);
 for(let v=0;v<11;v++)if(marks[v]<0){
   marks[v]=0;const Q=[v];
   while(Q.length){
     const p=Q.pop();
     for(const q of A[p]){
       if(marks[p]===marks[q])return true;
       if(marks[q]<0){marks[q]=marks[p]^1;Q.push(q);}
     }
   }
 }
 return false;
}
let fixtures=[];
let pool=[],pick=null;
function offer(item){
 for(const P of pool)if(incompatible(P,item)){pick=[P,item];return true;}
 if(!pool.some(P=>P.isolated===item.isolated&&JSON.stringify(P.quad)===JSON.stringify(item.quad))){
   pool.push(item);
 }
 return false;
}
let seed=20270102;
const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
for(let k=0;k<take;k++){
 pool=[];pick=null;
 const code=rnd()+2**32*(rnd()&15),a=(rnd()>>>12)&511,b=(rnd()>>>12)&511;
 const result=go(code,a,b,"directed334",20160);
 if(!result.pass){console.error(JSON.stringify({k,visited:result.loops,geometries:pool.length}));continue;}
 const row=decode(9,code);
 const arcs=[];
 for(let i=0;i<11;i++) for(let j=i+1;j<11;j++){
   const d=i===9&&j===10?1:bitsOut(row,a,b,i,j);
   arcs.push(d?[i,j]:[j,i]);
 }
 fixtures.push({k,code,a,b,xy:1,visits:result.loops,packings:pick,arcs});
}
if(fixtures.length===0)throw new Error("no two-leave fixture");
console.log(JSON.stringify({fixtures}));
`;
const take=Number(process.argv[2]??4);
vm.runInNewContext(source+extra,{require,console,take,process:{argv:[]}}, {filename:file});
