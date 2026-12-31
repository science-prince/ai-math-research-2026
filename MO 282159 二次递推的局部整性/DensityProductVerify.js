/* Node.js >=18. Recompute the certificate's valuation sums and CRT product. */
"use strict";

function verifyFast(table,C){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 const require=(ok,label)=>{if(!ok)throw new Error(label);};
 const grouped=new Map();
 for(const row of table.trim().split("\n").slice(1)){
  const [ps,xs,weights,life,n,d]=row.split("\t"), p=Number(ps), x=Number(xs);
  if(!grouped.has(p))grouped.set(p,{atoms:[],n:BigInt(n),d:BigInt(d)});
  const G=grouped.get(p);
  require(G.n===BigInt(n)&&G.d===BigInt(d),"inconsistent local fraction");
  require(!G.atoms.some(t=>t[0]===x),"duplicate image atom");
  G.atoms.push([x,BigInt(weights),life==="infinite"?null:Number(life)]);
 }
 require(grouped.size===C.oddPrimes,"missing prime");
 let a=1n,b=1n;
 for(const [p,G] of grouped){
  require(G.atoms.reduce((s,row)=>s+row[1],0n)===BigInt(p),"missing weight");
  const P=BigInt(p), K=Math.max(...G.atoms.map(row=>row[2]??0));
  const tail=G.atoms.filter(row=>row[2]===null).reduce((s,row)=>s+row[1],0n);
  let S=tail;
  for(let j=0;j<K;j++){
    const count=G.atoms.filter(row=>row[2]===null||row[2]>j).reduce((s,row)=>s+row[1],0n);
    S+=count*(P-1n)*P**BigInt(K-1-j);
  }
  const D=(P-1n)*P**BigInt(K);
  require(S*G.d===D*G.n,"independent valuation-sum check p="+p);
  a*=D-S;b*=D;
 }
 const g=gcd(a,b);a/=g;b/=g;
 require(a.toString()===C.numerator&&b.toString()===C.denominator,"independent exact product differs");
 require(a*10n**BigInt(C.strictPowerBound)<b,"strict inequality failed");
 return {verifiedPrimes:grouped.size,strictPowerBound:C.strictPowerBound,
         numeratorDigits:a.toString().length,denominatorDigits:b.toString().length};
}
const fs=require("node:fs"), path=require("node:path");
const rows=fs.readFileSync(path.join(__dirname,"DensityAtoms.tsv"),"utf8");
const data=JSON.parse(fs.readFileSync(path.join(__dirname,"DensityProduct.json"),"utf8"));
console.log(JSON.stringify(verifyFast(rows,data),null,2));
