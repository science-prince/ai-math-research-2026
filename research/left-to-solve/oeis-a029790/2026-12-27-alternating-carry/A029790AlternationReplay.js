#!/usr/bin/env node
"use strict";
// Independent exact replays for A029790. This never tests arbitrary lengths.
const {createHash} = require("node:crypto");
const cap=12, depth=160, maxTransitions=120000;
const pairs=[[0,7],[0,8],[1,2],[1,7],[1,8],[2,5],[2,6],[2,7],[3,8],[4,7],[5,7],[5,8],[6,8],[7,8]];
const known=new Set([2,3,7,8,22,47,53,77,92,157,187,188,192,552,558,577,707,772,922,2522,8338,17177,66888,575757,929522,1717177,8888588].map(BigInt));
const expected=[47,188,552,558,577,707,772,2522,8338,17177,66888,575757,1717177,8888588];
const insist=(b,m)=>{if(!b)throw Error(m);};
const sorted=s=>[...s].sort();
const sha=s=>createHash("sha256").update(s).digest("hex");
const mod=(x,d)=>(x%d+d)%d;
function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}
function legalTail(v,S){while(v){if(S.has(v%10n))return false;v/=10n;}return true;}
function exact(v,A){const s=String(v);return A.every(d=>s.includes(String(d)));}
let tBFS=0, tDFS=0, allGood=new Set(), termTests=0, termLast=0;
for(const ds of pairs){
  const A=ds.map(BigInt), S=new Set(A);
  let F=[[0n,10n,0]], p=1n, nBFS=0, nDFS=0, Q0=new Set(), Q1=new Set();
  const X=[],Y=Array.from({length:depth},()=>[]);
  for(let k=0;F.length&&k<depth;k++,p*=10n){
    const next=[];
    for(const [u,last,r] of F)for(const d of A){
      const t=r+Number(last===10n||last===d);
      if(t>cap)continue;
      nBFS++;
      insist(++tBFS<=maxTransitions,"BFS cap");
      const v=u+p*d,sq=v*v,cu=sq*v;
      if(S.has(sq/p%10n)||S.has(cu/p%10n))continue;
      next.push([v,d,t]);
      if(!d)continue;
      const h2=sq/(10n*p), h3=cu/(10n*p);
      if(legalTail(h2,S)&&legalTail(h3,S)&&exact(v,A))Q0.add(String(v));
      if(known.has(v))continue;
      let a=h2,b=h3,h=0,hit=false;
      while(h<64&&(a||b)){
        h++;
        if(a&&S.has(a%10n)||b&&S.has(b%10n)){hit=true;break;}
        a/=10n;b/=10n;
      }
      insist(hit,"Lean highBad guard");
      termTests++;termLast=Math.max(termLast,h);
    }
    X.push(next.map(([v,d,t])=>String(v)+":"+d+":"+t).sort());
    F=next;
  }
  insist(!F.length,"BFS depth unresolved");
  // Second engine: rational alternating continuations with signed carries.
  // The recursion is by number of alternating blocks, not depth.
  function go(v,p,k,d,r){
    const b=A[0]+A[1]-d, z=99n*v-(d+10n*b)*p;
    let sq=z*z, cu=z*z*z;
    function emit(){
      const sd=mod(sq,10n), cd=mod(9n*cu,10n);
      sq=(sq-9801n*sd)/10n;cu=(cu-970299n*cd)/10n;
      return [sd,cd];
    }
    for(let l=0;l<k;l++)emit();
    for(;;){
      nDFS++;insist(++tDFS<=maxTransitions&&k<depth,"DFS cap");
      const [s,c]=emit();if(S.has(s)||S.has(c))return;
      v+=p*d;p*=10n;
      Y[k++].push(String(v)+":"+d+":"+r);
      if(d&&legalTail(v*v/p,S)&&legalTail(v*v*v/p,S)&&exact(v,A))Q1.add(String(v));
      if(r<cap)go(v,p,k,d,r+1);
      d=A[0]+A[1]-d;
    }
  }
  for(const d of A)go(0n,1n,0,d,1);
  insist(nBFS===nDFS,"attempt mismatch");
  for(let j=0;j<depth;j++)insist(JSON.stringify(X[j]??[])===JSON.stringify(Y[j].sort()),"full (suffix,last,blocks) mismatch");
  insist(JSON.stringify(sorted(Q0))===JSON.stringify(sorted(Q1)),"term mismatch");
  for(const v of Q0)allGood.add(Number(v));
  console.log(JSON.stringify({alphabet:ds,firstEmpty:X.length,attempts:nBFS,passed:X.reduce((s,a)=>s+a.length,0),hash:sha(JSON.stringify(X)),terms:sorted(Q0)}));
}
insist(JSON.stringify([...allGood].sort((a,b)=>a-b))===JSON.stringify(expected),"unexpected qualifying numbers");
insist(tBFS===85857&&tDFS===85857&&termTests===52018&&termLast===25,"unexpected receipt");
console.log(JSON.stringify({bothAlgorithmsAgreeOnAllStates:true,tBFS,tDFS,termTests,termLast,expected}));
// Exhaust signed carries for every normalization of an oriented two-digit word.
const carries=[];let cases=0;
for(const S of pairs)for(const [a,b] of [S,S.slice().reverse()]){
 const w=a+10*b,g=gcd(99,w),d=99/g,q=w/g,G=d*d,rad=Math.max(q,d-q);
 const inv=[1,3,7,9].find(i=>mod(i*G,10)===1);
 let count=0,mx=0;
 for(let c=-rad*rad;c<G;c++)if(mod(c+q*q,d)===0){
  count++;let e=c,seen=false;
  for(let j=1;j<=27;j++){
   const t=mod(-e*inv,10);if(S.includes(t)){mx=Math.max(mx,j);seen=true;break;}
   e=(e+G*t)/10;insist(Number.isInteger(e),"carry not integral");
  }
  insist(seen,"alternation carry unresolved");
 }
 cases+=count;carries.push([a,b,d,q,count,mx]);
}
insist(cases===3178&&Math.max(...carries.map(r=>r[5]))===27,"unexpected carry receipt");
console.log(JSON.stringify({carryCases:cases,orientations:carries}));
// Whole prefix interval test. z = floor(n^e / 10^(e*tail)) belongs to the interval,
// and any digit of z is an occupied digit of n^e, shifted by e*tail.
const head=[];
for(const A of pairs)for(const [a,b] of [A,A.slice().reverse()]){
 if(!a)continue;
 let p=0n,row=null;
 for(let k=1;k<=12&&!row;k++){
  p=p*10n+BigInt(k%2?a:b);
  for(const e of [2n,3n]){
   const x=String(p**e),y=String((p+1n)**e-1n);
   if(x.length!==y.length)continue;
   for(let j=0;j<x.length&&x[j]===y[j];j++)if(A.includes(Number(x[j]))){
    row=[a,b,k,Number(e),x.length-1-j,Number(x[j])];
    break;
   }
   if(row)break;
  }
 }
 insist(row!==null,"leading orientation unresolved");head.push(row);
}
insist(head.length===26&&Math.max(...head.map(x=>x[2]))===12,"leading receipt");
console.log(JSON.stringify({leadingOrientations:head}));
