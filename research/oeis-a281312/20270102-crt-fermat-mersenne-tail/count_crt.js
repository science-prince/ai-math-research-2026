#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const initial=JSON.parse(fs.readFileSync('fermat-mersenne-wheel.json','utf8'));
const MAX=30000,CAP=230000;
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function bgcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function power(a,n,p){let r=1;for(;n;n=Math.floor(n/2)){if(n&1)r=r*a%p;a=a*a%p;}return r;}
function factor(n){
 const f=[];
 for(let q=2;q*q<=n;q+=(q===2?1:2))if(n%q===0){
    let m=1;while(n%q===0){n/=q;m*=q;}f.push([q,m]);
 }
 if(n>1)f.push([n,n]);return f;
}
function generate(B){
 const c=new Uint8Array(B+1),out=[];
 for(let i=2;i*i<=B;i++)if(!c[i])for(let j=i*i;j<=B;j+=i)c[j]=1;
 for(let p=5;p<=B;p+=2){
   if(c[p])continue;
   let m=p-1;
   for(const [q] of factor(m))while(m%q===0 && power(2,m/q,p)===1)m/=q;
   for(let a=0,t=1;a<m;a++,t=(t+t)%p)if(t===p-3){out.push([p,m,a]);break;}
 }
 return out;
}
function count(rows){
 rows=rows.map(r=>r.slice(0,3)).sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
 const cert=[];
 for(const [p,m,a] of rows){
   assert(p>1&&a<m&&power(2,m,p)===1&&(power(2,a,p)+3)%p===0);
   if(!cert.some(([q,d,x])=>m%d===0&&a%d===x))cert.push([p,m,a]);
 }
 const all=(1n<<BigInt(cert.length))-1n, fs=new Map(), facs=[];
 for(let j=0;j<cert.length;j++){
   const [_p,m,a]=cert[j], f=factor(m);facs.push(f);
   for(const [q,d] of f){
      if(!fs.has(q))fs.set(q,{q,mx:1,parts:[]});
      const r=fs.get(q);
      r.mx=Math.max(r.mx,d);r.parts.push([1n<<BigInt(j),d,a%d]);
   }
 }
 const vars=[...fs.values()].sort((x,y)=>y.parts.length-x.parts.length||x.mx-y.mx);
 const pos=new Map(vars.map((v,i)=>[v.q,i]));
 const ends=vars.map(()=>0n),memo=vars.map(()=>new Map()),suffix=new Array(vars.length+1);
 for(let j=0;j<facs.length;j++){
    const end=Math.max(...facs[j].map(([q,_d])=>pos.get(q)));
    ends[end]|=1n<<BigInt(j);
 }
 suffix[vars.length]=1n;
 for(let i=vars.length-1;i>=0;i--){
   const v=vars[i],ct=new Map();
   suffix[i]=suffix[i+1]*BigInt(v.mx);
   for(let r=0;r<v.mx;r++){
     let bad=0n;for(const [m,d,a] of v.parts)if(r%d!==a)bad|=m;
     const keep=all^bad;
     ct.set(keep,(ct.get(keep)??0n)+1n);
   }
   assert([...ct.values()].reduce((a,b)=>a+b,0n)===BigInt(v.mx));
   v.groups=[...ct.entries()];
 }
 let nod=0;
 function rec(i,active){
   if(active===0n)return suffix[i];
   assert(i<vars.length);
   const cache=memo[i];
   if(cache.has(active))return cache.get(active);
   if(++nod>CAP)throw new Error('bounded BDD cap '+CAP);
   let answer=0n;
   for(const [keep,k] of vars[i].groups){
     const next=active&keep;
     if(next&ends[i])continue;
     answer+=k*rec(i+1,next);
   }
   cache.set(active,answer);
   return answer;
 }
 const remaining=rec(0,all), total=suffix[0], g=bgcd(remaining,total);
 return {simple:cert.length,nod,vars:vars.map(x=>[x.q,x.mx,x.parts.length,x.groups.length]),
    total:String(total),remaining:String(remaining),ratio:[String(remaining/g),String(total/g)],cert};
}
const raw=generate(MAX), stages={};
const tests=[["baseline",initial.old],["dense1441440",initial.old.concat(initial.add)],
 [500,initial.old.concat(raw.filter(x=>x[0]<=500))], [2000,initial.old.concat(raw.filter(x=>x[0]<=2000))],
 [5000,initial.old.concat(raw.filter(x=>x[0]<=5000))], [10000,initial.old.concat(raw.filter(x=>x[0]<=10000))],
 [MAX,initial.old.concat(raw)]];
for(const [name,rs] of tests){
 try{
  const c=count(rs); const {cert,vars,...top}=c;
  stages[name]=c;fs.writeFileSync('crt-count-certificate.json',JSON.stringify(stages,null,2)+"\n");
  console.log(JSON.stringify({name,raw:rs.length,...top}));
 }catch(e){if(!String(e).includes("bounded BDD cap")) throw e; console.log(JSON.stringify({name,incomplete:String(e)}));}
}
assert(stages.baseline.ratio.join('/')===initial.ratios.base.join('/'));
assert(stages.dense1441440.ratio.join('/')===initial.ratios.improved.join('/'));
