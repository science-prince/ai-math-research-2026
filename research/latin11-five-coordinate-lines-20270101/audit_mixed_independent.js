#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const n=11,N=1<<n,full=N-1, U=Array.from({length:n},(_,i)=>i),pc=b=>31-Math.clz32(b);
const pop=Uint8Array.from({length:N},(_,s)=>s.toString(2).replaceAll('0','').length);
function normalize(s,mults,offsets){
 let lo=N;
 for(const a of mults)for(const b of offsets){
  let x=0,T=s;while(T){const z=T&-T;T^=z;x|=1<<((a*pc(z)+b)%n);}
  lo=Math.min(lo,x);
 }return lo;
}
function reps(k,mults,offsets){return Array.from({length:N},(_,s)=>s).filter(s=>pop[s]===k&&s===normalize(s,mults,offsets));}
const PAT=[
 ['2+1+2',reps(2,[1],[0]).map(m=>[3,1,m])],
 ['1+1+3',reps(3,U.slice(1),[0]).map(m=>[1,1,m])],
 ['3+2',reps(3,[1],U).map(m=>[m,3,0])],
 ['3+1+1',reps(3,U.slice(1),[0]).map(m=>[m,1,1])],
 ['2+2+1',reps(2,[1],[0]).map(m=>[3,m,1])]
];
function work(A,B,S,quota){
 const G=U.map(r=>Uint8Array.from(U.map(c=>(r+c)%n)));
 const I=new Uint16Array(n),J=new Uint16Array(n),K=new Uint16Array(n);
 for(const r of U)for(const c of U){
   let z=G[r][c],q=1<<z;
   if(A>>r&1||B>>c&1||S>>z&1){I[r]|=q;J[c]|=q;K[r]|=1<<c;}
 }
 const seq=U.slice().sort((a,b)=>pop[K[a]]-pop[K[b]]);
 let recent=[],checks=0,count=0,nodes=0,trNodes=0,retained=0;
 const affine=U.slice(1,10).flatMap(a=>U.map(b=>U.map(r=>(a*r+b)%n)));
 const rMatch=new Map();
 function is(X){
  let P=0,Q=0;
  for(const r of U){const b=1<<X[r],z=1<<G[r][X[r]];if((P&b)||(Q&z))return false;P|=b;Q|=z;}
  return P===full&&Q===full;
 }
 function cert(){
  count++;const stable=new Map();
  function include(P){
   const code=P.join(',');
   if(!stable.has(code)&&is(P))stable.set(code,P.slice());
  }
  for(const P of recent)include(P);
  retained+=stable.size===quota;
  for(const P of affine){if(stable.size>=quota)break;include(P);}
  if(stable.size<quota){
   const P=new Int8Array(n).fill(-1);
   function go(R,C,S){
    trNodes++;
    if(!R){include(Array.from(P));return;}
    let pos=-1,best=0,breadth=n+1,A0=R;
    while(A0){
     const b=A0&-A0,r=pc(b);A0^=b;
     let avail=0,B0=C;
     while(B0){const q=B0&-B0,c=pc(q);B0^=q;if(S>>G[r][c]&1)avail|=q;}
     const k=pop[avail];if(!k)return;
     if(k<breadth){pos=r;best=avail;breadth=k;if(k===1)break;}
    }
    let rem=best;
    while(rem&&stable.size<quota){
      const b=rem&-rem,c=pc(b),v=1<<G[pos][c];rem^=b;
      P[pos]=c;go(R^(1<<pos),C^b,S^v);
    }
   }
   go(full,full,full);
  }
  assert.equal(stable.size,quota,JSON.stringify({A,B,S,G:G.map(r=>Array.from(r))}));
  recent=[...stable.values()];
  recent.forEach(P=>{assert.ok(is(P));checks++;});
 }
 function next(t){
  if(t===n){cert();return;}
  const r=seq[t];
  function row(C,sy){
   nodes++;
   if(!C){assert.equal(sy,0);next(t+1);return;}
   let pos=-1,best=0,count=n+1,T=C;
   while(T){const b=T&-T,c=pc(b);T^=b;const w=sy&J[c],k=pop[w];
     if(!k)return;if(k<count){pos=c;best=w;count=k;if(k===1)break;}}
   let X=best;
   while(X){const b=X&-X,z=pc(b);X^=b;
     J[pos]^=b;G[r][pos]=z;row(C^(1<<pos),sy^b);J[pos]^=b;
   }
  }
  row(K[r],I[r]);
 }
 next(0);
 return {checks,count,nodes,trNodes,retained};
}
const quota=Number(process.argv[2]||3);
for(const [family,S] of PAT){
 if(process.argv[3]&&family!==process.argv[3])continue;
 let totals={checks:0,count:0,nodes:0,trNodes:0,retained:0};
 for(const [A,B,Z] of S){const r=work(A,B,Z,quota);for(const k of Object.keys(totals))totals[k]+=r[k];}
 console.log(JSON.stringify({family,patterns:S.length,quota,...totals}));
}
