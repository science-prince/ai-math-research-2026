#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const n=11,k=4,N=1<<n,full=N-1, U=Array.from({length:n},(_,i)=>i);
const Q=[[0,1,2,3],[0,1,2,4],[0,1,3,4],[0,1,2,5]];
const P=[];for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++){const L=[a,b,c,d];if(new Set(L).size!==4)continue;P.push([L,L.filter((z,i)=>z!==i).length]);}
const order=[0,1,10,2,9,3,8,4,7,5,6];
for(const A of Q) {
 const seen=A.map(a=>1<<a), Suffix=order.map(()=>new Uint16Array(4)), V=order.map(c=>A.map(a=>(a+c)%11));
 for(let j=10;j>=0;j--)for(let i=0;i<4;i++)Suffix[j][i]=(j===10?0:Suffix[j+1][i])|V[j].reduce((a,b)=>a|(1<<b),0);
 let visits=0,total=0,cost={};
 function dfs(d,w){
   visits++;
   if(d===11){assert.ok(seen.every(m=>m===full));total++;cost[w]=(cost[w]||0)+1;return;}
   if(seen.some((M,i)=>(M|Suffix[d][i])!==full))return;
   for(const [Pj,q] of P){if(w+q>10)continue;
      const X=V[d], a=1<<X[Pj[0]],b=1<<X[Pj[1]],c=1<<X[Pj[2]],e=1<<X[Pj[3]];
      if((seen[0]&a)||(seen[1]&b)||(seen[2]&c)||(seen[3]&e))continue;
      seen[0]|=a;seen[1]|=b;seen[2]|=c;seen[3]|=e;dfs(d+1,w+q);
      seen[0]^=a;seen[1]^=b;seen[2]^=c;seen[3]^=e;
   }
 }
 dfs(1,0);
 assert.deepEqual(cost,{0:1});
 console.log(JSON.stringify({rows:A,total,visits,cost}));
}
