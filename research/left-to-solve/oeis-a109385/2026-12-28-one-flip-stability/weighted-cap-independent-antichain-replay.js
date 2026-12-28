"use strict";
const crypto = require("node:crypto");
function pop(x) {let s=0;for(x>>>=0;x;x=(x&(x-1))>>>0)s++;return s;}
function monotone(d){
 let old=[0,1];
 for(let n=0;n<d;n++){
  const out=[],sh=2**n;
  for(const l of old)for(const h of old)if((l&~h)===0)out.push((l|(h<<sh))>>>0);
  old=out;
 }
 return old;
}
function check(k,qmin){
 const d=k-1, V=2**d, full=(2**V-1)>>>0;
 const prev=Array.from({length:V},(_,z)=>{let m=0;for(let i=0;i<d;i++)if(z&(1<<i))m|=1<<(z^(1<<i));return m>>>0;});
 const next=Array.from({length:V},(_,z)=>{let m=0;for(let i=0;i<d;i++)if(!(z&(1<<i)))m|=1<<(z|(1<<i));return m>>>0;});
 const data=monotone(d).map(U=>{
  let low=0,hi=0;
  for(let x=0;x<V;x++){
   if((U>>>x)&1){if(!(prev[x]&U))low|=1<<x;}
   else if((next[x]&~U)===0)hi|=1<<x;
  }
  return {U,low:low>>>0,hi:hi>>>0,lc:pop(low),hc:pop(hi),uc:pop(U)};
 });
 let pairs=0,rich=0,configs=0n;
 const ent=[], hist={};
 for(const L of data)for(const H of data)if((L.U&~H.U)===0){
  pairs++;
  const q=L.lc+pop(H.low&~L.U);
  hist[q]=(hist[q]??0)+1;
  if(q<qmin)continue;
  rich++;
  const f=(V-L.uc-pop(L.hi&H.U))+(V-H.uc-H.hc);
  configs+=1n<<BigInt(f);
  ent.push(BigInt(L.U)|(BigInt(H.U)<<BigInt(V)));
 }
 ent.sort((a,b)=>a<b?-1:a>b?1:0);
 const digest=crypto.createHash("sha256").update(ent.map(x=>x.toString(16).padStart(16,"0")).join("\n")+"\n").digest("hex");
 console.log("INDEPENDENT_K",k,"LOWER_MONOTONE_FAMILIES",data.length,"MONOTONE_PAIRS",pairs,
  "NEAR_MAX",rich,"TRUTH_CONFIGS",configs.toString(),"UPSETS_SHA256",digest,"HIGH_HIST",JSON.stringify(Object.fromEntries(Object.entries(hist).filter(a=>Number(a[0])>=qmin))));
}
check(5,8);
check(6,15);
