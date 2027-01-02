#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const M=1441440,B=1000000;
const old=[
 [7,3,2],[5,4,1],[13,12,10],[11,10,3],[19,18,4],[29,28,19],[61,60,36],
 [211,210,148],[2521,1260,1180],[97,48,43],[67,66,6],[103,51,9],[193,96,90],
 [53,52,43],[79,39,10],[101,100,19],[271,135,63],[197,196,83]
];
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function mpow(a,n,p){let b=1;while(n){if(n%2)b=b*a%p;a=a*a%p;n=Math.floor(n/2);}return b;}
const barred=new Uint8Array(M);
function cover(mod,r){assert(M%mod===0&&r<mod);let newR=0;for(let j=r;j<M;j+=mod)if(!barred[j]){barred[j]=1;newR++;}return newR;}
const outside=[];
for(const [p,m,a] of old){
 assert(mpow(2,m,p)===1 && (mpow(2,a,p)+3)%p===0);
 if(M%m===0)cover(m,a);else{
   const g=gcd(M,m),d=m/g;
   outside.push([g,d,a%g]);
 }
}
for(let i=0;i<outside.length;i++)for(let j=0;j<i;j++)assert(gcd(outside[i][1],outside[j][1])===1);
const ext=outside.reduce((k,v)=>k*v[1],1);
function measure(){
 let allowed=0,weighted=0;
 for(let i=0;i<M;i++)if(!barred[i]){
   allowed++;let n=1;
   for(const [g,d,a] of outside)n*=i%g===a?d-1:d;
   weighted+=n;
 }
 return {allowed,weighted};
}
const base=measure(), isComposite=new Uint8Array(B+1), add=[];
for(let p=2;p*p<=B;p++)if(!isComposite[p])for(let j=p*p;j<=B;j+=p)isComposite[j]=1;
let primes=0, smooth=0, factors=0,sumPeriods=0, maxFactor=0;
for(let p=5;p<=B;p+=2){
 if(isComposite[p])continue;
 primes++;
 if(mpow(2,M,p)!==1)continue;
 smooth++;let m=M;
 for(const l of [2,3,5,7,11,13])while(m%l===0&&mpow(2,m/l,p)===1)m/=l;
 sumPeriods+=m;
 let found=-1;
 for(let j=0,r=1;j<m;j++,r=(r+r)%p)if((r+3)%p===0){found=j;break;}
 if(found<0)continue;
 factors++;
 const gain=cover(m,found);
 if(gain>0){
   add.push([p,m,found,gain]);
   maxFactor=Math.max(maxFactor,p);
 }
}
const improved=measure();
const total=M*ext;
const getRatio=x=>{const d=gcd(x,total);return [x/d,total/d];};
const results={M,B,old,oldOutsideCRT:outside,add,primes,smooth,factors,sumPeriods,maxFactor,
               total,base,improved,ratios:{base:getRatio(base.weighted),improved:getRatio(improved.weighted)}};
fs.writeFileSync(process.argv[2],JSON.stringify(results,null,2)+"\n");
console.log(JSON.stringify({...results,add:add.length,old:old.length}));
