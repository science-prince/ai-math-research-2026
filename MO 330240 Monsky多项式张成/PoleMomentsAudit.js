/* Node.js >= 18. Exact arithmetic; no network or external data. */
"use strict";
const start=Date.now(),N=14000,END=745;
const check=(ok,label)=>{if(!ok)throw new Error(label);};
const top=b=>{const h=b.toString(16);return 4*(h.length-1)+(31-Math.clz32(parseInt(h[0],16)));};
function indices(h){
  const A=[];
  for(let j=h.length-1,k=0;j>=0;j--,k+=4){const b=parseInt(h[j],16);for(let m=0;m<4;m++)if(b>>m&1)A.push(k+m);}
  return A;
}
function original(n){
  const A=[0n,0n,1n,2n];
  for(let i=4;i<=n;i++)A.push((A[i-4]<<4n)^(A[i-3]<<2n)^(A[i-2]<<1n));
  return A;
}
function echelon(A){
  const P=[],W=[];
  for(let n=0;n<A.length;n++){
    let f=A[n],u=1n<<BigInt(n);
    while(f){
      const d=top(f);
      if(!P[d]){P[d]=f;W[d]=u;break;}
      f^=P[d];u^=W[d];
    }
  }
  function witness(d){
    let f=1n<<BigInt(d),u=0n;
    while(f){
      const k=top(f);
      if(!P[k])return null;
      f^=P[k];u^=W[k];
    }
    return u;
  }
  return {P,witness};
}
function lucasRow(n){
  if(n<2)return 0n;
  const m=n-2, words=new Uint32Array((m>>>5)+1);
  for(let i=(m+1)>>>1;i<=m;i++){
    const k=m-i;
    if(((i-k)&(3*k+2))===0)words[i>>>5]|=(1<<(i&31));
  }
  const h=Array.from(words,x=>x.toString(16).padStart(8,"0")).reverse().join("");
  return BigInt("0x"+h);
}
function powers(X){
  const L=1024, P=[1n,0n,0n]; let checks=0;
  for(let n=3;n<=L;n++)P[n]=(P[n-2]<<1n)^(P[n-3]<<3n);
  for(let j=0;3*j+1<=L;j++){
    const f=indices(X[j].toString(16)).reduce((s,d)=>s^(1n<<BigInt(3*d+5)),0n);
    check(P[3*j+1]===f,"P_(3j+1)=a^5 A_j(a^3) "+j);
    checks++;
  }
  for(let j=0;6*j+4<=L;j++){
    const f=indices(P[3*j+2].toString(16)).reduce((s,d)=>s^(1n<<BigInt(2*d)),0n);
    check(P[6*j+4]===f,"P_(6j+4)=P_(3j+2)^2 "+j);
    checks++;
  }
  check(P[5]===16n,"P5=a^4");
  return checks+1;
}
const A=original(N), {P,witness}=echelon(A);
const rawFirstGap=P.findIndex((x,i)=>!P[i]);
const witnesses=[], rescue=[], LC=new Map();
let calls=0,maxIndex=0,largest=0;
for(let d=0;d<=END;d++){
  let j=d,w=witness(j);
  while(!w&&4*j+5<=N){j=4*j+5;w=witness(j);}
  check(!!w,"missing source witness for degree "+d);
  const h=w.toString(16), I=indices(h); let S=0n;
  for(const i of I){
    if(!LC.has(i))LC.set(i,lucasRow(i));
    const L=LC.get(i);
    check(L===A[i],"recurrence/Lucas row mismatch "+i);
    S^=L; calls++; if(i>maxIndex)maxIndex=i;
  }
  check(S===(1n<<BigInt(j)),"independent exact monomial replay failed "+d);
  witnesses.push([d,j,h]); if(d!==j)rescue.push([d,j,h]); if(j>largest)largest=j;
}
const output={rowIndexCap:N,rawFirstMissingDegreeAtCap:rawFirstGap,sourceRank:P.filter(Boolean).length,
  verifiedContiguousMomentDegrees:[0,END],verifiedExactMonomialWitnesses:witnesses.length,
  distinctLucasRowsChecked:LC.size,LucasRowUses:calls,largestUsedInputIndex:maxIndex,
  largestSourceMonomialDegree:largest,powerCrossChecks:powers(A),
  frobeniusRescueDegrees:rescue.map(([d,j])=>[d,j]),milliseconds:Date.now()-start};
check(rawFirstGap===170&&witnesses.length===746&&rescue.length===30&&LC.size===8545&&calls===440990&&maxIndex===13889,"replay counts changed");
globalThis.auditLine=JSON.stringify(output,null,2);
globalThis.rescueTSV="# Degree d is forced zero for a rational annihilator via a source monomial t^j.\n# Each bit i of the hex source mask selects A_i in the exact combination giving t^j.\nd\tj\thex-mask\n"+rescue.map(r=>r.join("\t")).join("\n")+"\n";
if(typeof console!=="undefined"){
  console.log(globalThis.auditLine);
  if(typeof process!=="undefined"&&process.argv.includes("--rescue-witnesses"))process.stdout.write(globalThis.rescueTSV);
}
