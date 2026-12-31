/* Exact fixed-window replay of the published D5 period; Node.js >= 18. */
"use strict";
const now=Date.now(), M=16, from=635, period=6720, LIMIT=from+period+M;
const D=[1,2,4,8,16], key=a=>a.reduce((s,x)=>s*33+x,0);
const assert=(p,s)=>{if(!p)throw new Error(s);};
function moves(a){
 const out=[];
 for(let j=1;j<a.length;j++)for(let i=0;i<j;i++){
    const b=a.slice(); b[j]-=b[i];
    if(b[j]===0)b.splice(j,1);else b.sort((x,y)=>x-y);
    out.push(b);
 }
 return out;
}
const unique=new Map(), stack=[], roots=[];
function add(a){const s=key(a);if(!unique.has(s)){stack.push(a);unique.set(s,a);}}
for(let m=1;m<32;m++){const S=D.filter((_,i)=>m>>i&1);roots.push(key(S));add(S);}
while(stack.length)for(const b of moves(stack.pop()))add(b);
const sum=a=>a.reduce((s,x)=>s+x,0), A=[...unique.values()].sort((a,b)=>sum(a)-sum(b)||key(a)-key(b));
const idx=new Map(A.map((a,i)=>[key(a),i])), rid=roots.map(k=>idx.get(k));
const child=A.map(a=>[...new Set(moves(a).map(b=>idx.get(key(b))))]);
assert(A.length===1036&&child.every((B,i)=>B.every(j=>j<i)),"closure");
const memo=new Map();
function exact(a){
 const k=key(a),v=memo.get(k);if(v!==undefined)return v;
 const r=moves(a).every(x=>!exact(x))?1:0;
 memo.set(k,r);return r;
}
const rows=A.map(a=>{
 const R=new Uint8Array(LIMIT);R[0]=exact(a);
 for(let n=1;n<=M;n++)R[n]=exact(a.concat(n).sort((x,y)=>x-y));
 return R;
});
// Direct column sweep, intentionally without searching for row periods.
for(let n=M+1;n<LIMIT;n++)for(let i=0;i<A.length;i++){
 const B=A[i];
 rows[i][n]=child[i].every(j=>!rows[j][n])&&B.every(x=>!rows[i][n-x])?1:0;
}
for(let i=0;i<A.length;i++)for(let j=0;j<M;j++)
 assert(rows[i][from+j]===rows[i][from+period+j],"window mismatch "+i+" "+j);
const S=[];
for(let n=from;n<from+period;n++)if(rid.every(i=>rows[i][n]))S.push(n%period);
S.sort((a,b)=>a-b);
const T=S.filter(k=>S.includes((2*k)%period)).map(k=>2*k);
assert(S.length===113&&T.length===60,"wrong residue count");
const early=[];
for(let n=17;n<from;n++)if(rid.every(i=>rows[i][n]))early.push(n);
const out={seed:D,closureRows:A.length,lastColumn:LIMIT-1,verifiedWindowPairs:A.length*M,
 from,period,earlyExtensionsD5:early,tailResiduesD5:S,necessaryResiduesD6:T,commonModulusD6:2*period,
 D6TailFrom:2*from,elapsedMilliseconds:Date.now()-now};
globalThis.auditLine=JSON.stringify(out,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
