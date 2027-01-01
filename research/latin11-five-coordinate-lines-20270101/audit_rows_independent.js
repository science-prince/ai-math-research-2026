#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const W=11,M=1<<W,full=M-1,ints=Array.from({length:W},(_,i)=>i);
const pc=b=>31-Math.clz32(b), pop=Uint8Array.from({length:M},(_,m)=>m.toString(2).replaceAll('0','').length);
function affineRepresentative(A) {
 const t=[];
 for(let a=1;a<W;a++)for(let b=0;b<W;b++)t.push(A.reduce((m,r)=>m+(1<<((a*r+b)%W)),0));
 return Math.min(...t);
}
const reps=(k)=>Array.from({length:M},(_,m)=>m).filter(m=>pop[m]===k).filter(m=>affineRepresentative(ints.filter(r=>m>>r&1))===m).map(m=>ints.filter(r=>m>>r&1));
function perm(k){
 const res=[],P=[];
 function go(U){if(P.length===k){res.push(P.slice());return;}for(let i=0;i<k;i++)if(!(U>>i&1)){P.push(i);go(U|(1<<i));P.pop();}}
 go(0);return res;
}
function run(A, target){
 const k=A.length, nQ=1<<k, P=perm(k);
 assert.ok(P.length<=128);
 const order=(process.argv[4]==='consecutive'?ints:[0,1,10,2,9,3,8,4,7,5,6]);
 const fixed=intss(A);
 const T=Array.from({length:M},()=>null), paths=Array.from({length:M},()=>null);const all=[];
 for(let a=0;a<M;a++)if(pop[a]===k){T[a]=new Uint8Array(M);paths[a]=new Int32Array(M).fill(-1);all.push(a);}
 const walk=new Uint8Array(fixed.length);
 let coreCount=0;
 function fixedSc(q,usedC,usedS){
  if(q===fixed.length){
   const i=full^usedC,j=full^usedS;
   assert.ok(T[i][j]<255);
   if(!T[i][j]++)paths[i][j]=walk.reduce((s,a)=>s*11+a,0);
   coreCount++;return;
  }
  // Independent symbol-first generation.
  let SS=full^usedS;
  while(SS){const b=SS&-SS,s=pc(b),c=(s-fixed[q]+11)%11;SS^=b;
    if(usedC>>c&1)continue;walk[q]=c;fixedSc(q+1,usedC|(1<<c),usedS|b);}
 }
 fixedSc(0,0,0);
 const matrix=[],Allowed=Array.from({length:k},()=>Array.from({length:nQ},()=>[0,0,0,0]));
 for(let i=0;i<k;i++)for(let B=0;B<nQ;B++)for(let j=0;j<P.length;j++)if(B>>P[j][i]&1)Allowed[i][B][j>>5]|=1<<(j&31);
 const usable=order.map(c=>Uint8Array.from({length:M},(_,U)=>A.reduce((m,a,t)=>m|((U>>((a+c)%W)&1)?0:1<<t),0)));
 const shift=order.map(c=>A.map(a=>(a+c)%W));
 const seen=new Uint16Array(k), g=Array.from({length:k},()=>new Uint8Array(nQ));
 const visit=Array(W+1).fill(0), passed=Array(W+1).fill(0);
 let counts=0,trunc=0,maxLevel=0;
 A.forEach((a,i)=>{seen[i]=1<<a;g[i][0]=a;});
 const C=Array(W+1).fill(0);order.forEach((o,i)=>C[i+1]=C[i]|(1<<o));
 function known(depth) {
   let z=0;const m=(1<<depth)-1;
   function rec(i,BU,U,V){
     if(i===k){z+=T[U][V];return;}
     let rem=m&~BU;
     while(rem&&z<target){
       const b=rem&-rem,j=pc(b),d=1<<g[i][j];rem^=b;
       if(d&V)continue;rec(i+1,BU|b,U|(1<<order[j]),V|d);
     }
   }
   rec(0,0,0,0);return z;
 }
 function branch(depth) {
  visit[depth]++;maxLevel=Math.max(maxLevel,depth);
  if(depth>=k){let wc=known(depth);counts++;if(wc>=target){passed[depth]++;trunc++;return;}}
  if(depth===W)assert.fail('threshold not reached on a full patch: '+JSON.stringify(g.map(t=>Array.from(t).slice(0,W))));
  let w0=-1,w1=-1,w2=-1,w3=-1;
  for(let i=0;i<k;i++){const b=Allowed[i][usable[depth][seen[i]]];w0&=b[0];w1&=b[1];w2&=b[2];w3&=b[3];}
  const words=[w0,w1,w2,w3];
  for(let i=0;i<4;i++){
    let U=words[i]>>>0;while(U){const b=U&-U,id=32*i+pc(b),perm=P[id];U=(U^b)>>>0;
      for(let r=0;r<k;r++){const z=shift[depth][perm[r]];g[r][depth]=z;seen[r]|=1<<z;}
      branch(depth+1);
      for(let r=0;r<k;r++)seen[r]^=1<<g[r][depth];
    }
  }
 }
 branch(1);
 return {A,target,coreCount,counts,trunc,maxLevel,visit,passed};
}
function intss(A){return ints.filter(r=>!A.includes(r)).reverse();}
const target=Number(process.argv[2]||8), want=Number(process.argv[3]??-1);
for(const [i,A] of reps(5).entries()){
 if(want>=0&&i!==want)continue;
 console.log(JSON.stringify(run(A,target)));
}
