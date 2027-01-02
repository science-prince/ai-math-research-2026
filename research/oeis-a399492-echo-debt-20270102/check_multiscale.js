#!/usr/bin/env node
'use strict';
const {createHash}=require('node:crypto');
const p=[0,1],S=new Set(p),g=[1];
for(let n=1;n<4800;n++){
 const gap=g[n-1];let hits=0;
 for(let j=0;j<=n;j++) if(S.has(p[j]+gap))++hits;
 const step=1+hits;g.push(step);p.push(p[n]+step);S.add(p[n+1]);
}
console.log('n='+g.length+' sha256='+createHash('sha256').update(g.join(',')).digest('hex'));
let nb=0,nk=0;
for(let n of [792,996,1198,1792,2000,2207,2500,3210,4000,4500]){
 let t=Math.floor(Math.sqrt(200*n/99));
 while(99*(t+1)**2<=200*n)t++;while(99*t*t>200*n)t--;
 for(let r=0;r<g.length-n;r+=137){
   let corr=0,bound=0,w=0,sum=0;
   let actual=new Uint32Array(t+1);
   for(let i=0;i<=n;i++){
     sum+=g[r+i];
     if(i<n){const z=g[r+i]+g[r+i+1];w+=z;if(z<=t)actual[z]++;}
   }
   for(let k=1,seen=0;k<=t;k++){
     seen+=actual[k];
     let M=k*(k-1)/2-seen;
     let j=Math.max(0,Math.floor(k/10)-2);
     bound+=j*(j-1)/2;corr+=M;
     if(corr<bound||M<j*(j-1)/2)throw Error('scale '+k);
     nk++;
   }
   if(w<n*(t+1)-(t*t*t-t)/6+corr)throw Error('integral weights');
   if(9n*(132n*BigInt(sum)+23n*BigInt(n))**2n<35200n*BigInt(n)**3n)throw Error('constant');
   nb++;
 }
}
console.log('actual_local_blocks='+nb+' nested_hole_checks='+nk);
console.log('INDEPENDENT_MULTISCALE_EXIT0');
