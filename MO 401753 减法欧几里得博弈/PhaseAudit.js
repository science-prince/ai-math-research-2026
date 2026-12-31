/* Nonconclusive residue projection pilot; Node.js >=18. Use --five for the extra row. */
"use strict";

function closure(B){
 const K=a=>a.reduce((s,x)=>s*33+x,0), M=new Map(), stack=[];
 const add=a=>{const k=K(a);if(!M.has(k)){M.set(k,a);stack.push(a);}};
 for(const a of B)add(a);
 while(stack.length){
  const a=stack.pop();
  for(let i=1;i<a.length;i++)for(let j=0;j<i;j++){
    const b=a.slice();b[i]-=b[j];if(b[i])b.sort((x,y)=>x-y);else b.splice(i,1);add(b);
  }
 }
 const sum=a=>a.reduce((s,x)=>s+x,0);
 return [...M.values()].sort((a,b)=>sum(a)-sum(b)||K(a)-K(b));
}
function evaluation(V,cap,roots){
 const K=a=>a.reduce((s,x)=>s*33+x,0),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 const index=new Map(V.map((a,i)=>[K(a),i]));
 const memo=new Map(), failed=Array(V.length), got=Array(V.length), st=Date.now();
 const hist={};let cells=0,steps=0,timeout=0,lcmlimit=0,missing=0,bytes=0;
 function isP(a){
   const k=K(a),M=memo.get(k);
   if(M!==undefined)return M;
   for(let i=a.length-1;i>0;i--)for(let j=0;j<i;j++){
     const b=a.slice(); b[i]-=b[j];if(b[i])b.sort((x,y)=>x-y);else b.splice(i,1);
     if(isP(b)){memo.set(k,0);return 0;}
   }
   memo.set(k,1);return 1;
 }
 function at(F,n){const j=n<F.end?n:F.from+(n-F.from)%F.period;return (F.bits[j>>5]>>>(j&31))&1;}
 const acc=[];
 for(let i=0;i<V.length;i++){
   if(steps>50e6||bytes>12e6){failed[i]=["bounded replay stopped"];continue;}
   const a=V[i],m=a.at(-1),children=new Set();
   for(let j=1;j<a.length;j++)for(let k=0;k<j;k++){
     const b=a.slice(); b[j]-=b[k];if(b[j])b.sort((x,y)=>x-y);else b.splice(j,1);
     const q=index.get(K(b));if(!(q<i))throw Error("bad topological order");children.add(q);
   }
   const childrenArr=[...children],C=childrenArr.map(j=>got[j]);
   if(C.some(z=>!z)){failed[i]=["dependencies",childrenArr.filter(j=>!got[j]).slice(0,3)];missing++;continue;}
   let P=1, first=m+1;
   for(const F of C){P=P/gcd(P,F.period)*F.period; first=Math.max(first,F.from);if(P>cap)break;}
   if(P>cap){failed[i]=["lcm",P];lcmlimit++;continue;}
   const end=first+Math.max(1024,Math.min(32*P,cap));
   const mask = (2**m-1)>>>0, need=a.reduce((v,n)=>(v|(1<<(n-1)))>>>0,0);
   const Y=new Uint32Array((end>>>5)+1);
   let window=isP(a);Y[0]=window;
   for(let n=1;n<=m;n++){
     const b=[...a,n].sort((x,y)=>x-y), r=isP(b);
     if(r)Y[n>>5]|=(1<<(n&31));
     window=((window<<1)|r)&mask;
   }
   const seen=new Map(); let stop=0,from=0,period=0, anchor=first;
   for(let n=m+1;n<=end;n++){
     if(n===anchor){
       if(seen.has(window)){from=seen.get(window);stop=n;period=n-from;break;}
       seen.set(window,n);anchor+=P;
     }
     let r=0;
     if(!(window&need)){
       r=1;
       for(let j=0;j<C.length;j++)if(at(C[j],n)){r=0;break;}
       if(r)Y[n>>5]|=1<<(n&31);
     }
     window=((window<<1)|r)&mask;steps++;
   }
   if(!stop){failed[i]=["timeout",P];timeout++;continue;}
   function getRaw(j){return Y[j>>5]>>>(j&31)&1;}
   // Minimize the period on its now certified recurring word.
   for(let t=1;t<period;t++){
     if(period%t)continue;
     let pass=true;
     for(let j=0;j<period;j++)if(getRaw(from+j)!==getRaw(from+j%t)){pass=false;break;}
     if(pass){period=t;stop=from+t;break;}
   }
   const bits=Y.slice(0,((stop-1)>>>5)+1);
   got[i]={bits,from,period,end:stop}; cells+=stop;bytes+=bits.byteLength;
   hist[period]=(hist[period]||0)+1;
 }
 const maxP=Math.max(...Object.keys(hist).map(Number));
 function childrenPeriods(a){const R=[];for(let i=1;i<a.length;i++)for(let j=0;j<i;j++){const b=[...a];b[i]-=b[j];if(b[i])b.sort((x,y)=>x-y);else b.splice(i,1);const k=index.get(K(b));R.push([b,got[k]?.period]);}return R;}
 const records=roots.map(a=>{const id=index.get(K(a));const F=got[id];return {a,id,from:F?.from,period:F?.period,failed:failed[id],deps:failed[id]?.[0]==="dependencies"?failed[id][1].map(j=>[V[j],failed[j]]):undefined};});
 return {got,at,index,K,report:{ms:Date.now()-st,rows:V.length,good:got.filter(Boolean).length,timeout,lcmlimit,missing,maxP,cells,steps,bytes,memo:memo.size,records,originFailures:failed.flatMap((x,i)=>x&&x[0]!=="dependencies"?[[i,V[i],x,childrenPeriods(V[i])]]:[])}};
}
function allSubsets(A){
 const B=[];
 for(let s=1;s<1<<A.length;s++)B.push(A.filter((_,i)=>s>>i&1));
 return B;
}

function partial(V, B, S, sol, modulus, colsCap){
 const st=Date.now(),M=modulus,K=sol.K,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 const R=Array(V.length), on=Array(V.length).fill(0), count=[];
 const Q=new Int32Array(M), T=new Int32Array(M), prereq=new Uint8Array(M), last=new Int32Array(M), allow=new Uint8Array(M);
 let nonExactBits=0,exactBits=0,queueSteps=0, mem=0;
 for(let i=0;i<V.length;i++){
   if(mem+M>colsCap)break;
   const row=V[i],F=sol.got[i], status=new Uint8Array(M);R[i]=status;mem+=M;
   if(F){
     const g=gcd(M,F.period), tag=new Uint8Array(g);
     for(let j=0;j<F.period;j++)tag[(F.from+j)%g]|=sol.at(F,F.from+j)?2:1;
     for(let r=0;r<M;r++){const t=tag[r%g];if(t!==3){status[r]=t;exactBits++;}}
     on[i]=F.from;continue;
   }
   const children=new Set();
   for(let j=1;j<row.length;j++)for(let k=0;k<j;k++){
     const b=row.slice();b[j]-=b[k];if(b[j])b.sort((x,y)=>x-y);else b.splice(j,1);
     const q=sol.index.get(K(b));if(!(q<i))throw Error("closure error");children.add(q);
   }
   const C=[...children], Cs=C.map(j=>R[j]), m=row.at(-1), A=[...new Set(row)];
   const thresh=Math.max(m+1,...C.map(j=>on[j]));
   T.fill(0); prereq.fill(0); last.fill(0);allow.fill(0);
   let head=0,tail=0,latest=thresh;
   function put(r,c,t){
     if(status[r]){if(status[r]!==c)throw Error("residue conflict "+[row,r]);return;}
     status[r]=c;T[r]=t; if(t>latest)latest=t;
     Q[tail++]=r;
   }
   for(let n=0;n<M;n++){
     let G=1;
     for(const b of Cs){const z=b[n];if(z===2){G=2;break;}if(z===0)G=0;}
     if(G===2)put(n,1,thresh);
     else if(G===1)allow[n]=1;
   }
   while(head<tail){
     const r=Q[head++], z=status[r]; queueSteps++;
     for(const lag of A){
       const j=(r+lag)%M, when=Math.max(thresh,T[r]+lag);
       if(z===2){put(j,1,when);continue;}
       if(!allow[j])continue;
       prereq[j]++;if(when>last[j])last[j]=when;
       if(prereq[j]===A.length)put(j,2,last[j]);
     }
   }
   nonExactBits+=tail;on[i]=latest;
 }
 const event=[];let tail=1250,E=S.slice();
 for(const a of B){
   if(!a.includes(32))continue;
   const i=sol.index.get(K(a));
   if(!R[i])continue;
   const good=[],bad=[],unknown=[];
   for(const n of E){const x=R[i][n];if(x===1)bad.push(n);if(x===2)good.push(n);if(x===0)unknown.push(n);}
   if(bad.length){tail=Math.max(tail,on[i]);E=E.filter(n=>R[i][n]!==1);}
   event.push({a,id:i,bad,ps:good.length,unknown:unknown.length,on:on[i],exact:!!sol.got[i]});
 }
 return {event,tail,remaining:E,ms:Date.now()-st,exactBits,nonExactBits,queueSteps,mem};
}

const steps=(typeof process==="undefined"?[]:process.argv);
const five=steps.includes("--five");
const B=five?[[1,2,4,8,32]]:allSubsets([1,2,4,8,16,32]).filter(a=>a.length<=4);
const V=closure(B), E=evaluation(V,five?180000:150000,B);
const P=partial(V,B,[832,960,1024,1216,1472,1664,1728,1792,1856,1920,2048,2112,2304,2496,2944,3328,3776,3840,4096,4160,4224,4608,4992,5056,5888,5952,6144,6400,6656,7552,7680,7744,7936,8192,8384,8448,8512,8576,8640,8768,8832,9024,9216,9664,9920,9984,10048,10496,10560,10816,10880,10944,11328,11712,11776,12608,12672,12864,13120,13376],E,13440,five?55e6:50e6);
const out={exactRows:E.report.good,totalRows:E.report.rows,exactMilliseconds:E.report.ms,
   projectedCertainNewPhases:P.nonExactBits,certifiedExactPhaseSeeds:P.exactBits,projectionMilliseconds:P.ms,
   remainingCandidateClasses:P.remaining.length,events:P.event.filter(x=>x.bad.length||!x.exact&&x.ps)};
if(typeof console!=="undefined")console.log(JSON.stringify(out,null,2));
