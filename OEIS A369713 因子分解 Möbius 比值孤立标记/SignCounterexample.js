#!/usr/bin/env node
"use strict";
const crypto=require("node:crypto");
const key=x=>x.join(","),sort=x=>x.sort((a,b)=>a-b),lex=(x,y)=>{for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;};
function* parts(n,m=1){if(n===0){yield [];return;}for(let j=m;j<=n;j++)for(let tail of parts(n-j,j))yield [j,...tail];}
const Ws=[[...Array(6).fill(1),...Array(2).fill(2),...Array(4).fill(3)],[...Array(7).fill(1),...Array(8).fill(2)],[...Array(6).fill(1),...Array(6).fill(3)]];
function enumerate(X){
 let states=new Map([["",[]]]);
 for(let v of X){let next=new Map();for(let y of states.values()){
  let q=sort([...y,v]);next.set(key(q),q);
  for(let i=0;i<y.length;i++){if(i&&y[i]===y[i-1])continue;let q=[...y];q[i]+=v;sort(q);next.set(key(q),q);}
 }states=next;}return states;
}
let certs={};
for(let W of Ws){
 let n=W.reduce((s,x)=>s+x,0),P=[...enumerate(W).values()].sort((x,y)=>x.length-y.length||lex(x,y)),idx=new Map(P.map((x,i)=>[key(x),i])),M=[],rows=[],hist=Array(W.length).fill(0n);
 for(let i=0;i<P.length;i++){
  let x=P[i],U=[...enumerate(x).keys()].filter(z=>z!==key(x)).map(z=>idx.get(z)).sort((a,b)=>a-b),C=U.filter(j=>P[j].length===x.length-1);
  if(U.some(j=>!(Number.isInteger(j)&&j<i)))throw Error("not upper");
  let m=x.length===1?1n:-U.reduce((s,j)=>s+M[j],0n);M.push(m);hist[x.length-1]+=m;
  if(m>BigInt(Number.MAX_SAFE_INTEGER)||m<-BigInt(Number.MAX_SAFE_INTEGER))throw Error("serialization");
  rows.push([x,Number(m),C,U]);
 }
 if(n>=23){
  let d=n===23?2:3,c=n===23?8:6,capacity=[...parts(n)].filter(x=>x.reduce((s,i)=>s+Math.floor(i/d),0)>=c);
  if(capacity.length!==P.length||capacity.some(x=>!idx.has(key(x))))throw Error("capacity");
 }
 let data=JSON.stringify(rows),digest=crypto.createHash("sha256").update(data).digest("hex"),last=M.at(-1);
 console.log(`n=${n} rows=${rows.length} value=${last} card=${W.length} signed=${W.length%2?last:-last} rank_sums=[${hist.join(", ")}] data_sha256=${digest}`);
 certs[n]=rows;
}
if(process.argv.includes("--data"))console.log(JSON.stringify(certs));
