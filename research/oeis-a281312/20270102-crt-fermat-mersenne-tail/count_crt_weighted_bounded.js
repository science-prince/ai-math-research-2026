#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),vm=require('node:vm');
const source=fs.readFileSync('count_crt.js','utf8');
const end=source.indexOf('const raw=generate(MAX), stages={};');
if(end<0)throw new Error('expected candidate enumeration boundary');
const stage=String.raw`
function countWeighted(rows){
 rows=rows.map(r=>r.slice(0,3)).sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
 const cert=[];
 for(const [p,m,a] of rows){
   assert(p>1&&a<m&&power(2,m,p)===1&&(power(2,a,p)+3)%p===0);
   if(!cert.some(([_q,d,x])=>m%d===0&&a%d===x))cert.push([p,m,a]);
 }
 const initial=(1n<<BigInt(cert.length))-1n, fs=new Map(), facs=[], soft=cert.map(()=>1n);
 for(let j=0;j<cert.length;j++){
   const [_p,m,a]=cert[j], f=factor(m);facs.push(f);
   for(const [q,d] of f){
      if(!fs.has(q))fs.set(q,{q,mx:1,parts:[]});
      const r=fs.get(q);
      r.mx=Math.max(r.mx,d);r.parts.push([j,1n<<BigInt(j),d,a%d]);
   }
 }
 let modulus=1n, pri=0;
 for(const [q,v] of fs){
   modulus*=BigInt(v.mx);
   if(v.parts.length===1){soft[v.parts[0][0]]*=BigInt(v.mx);fs.delete(q);pri++;}
 }
 const vars=[...fs.values()].sort((x,y)=>y.parts.length-x.parts.length||x.mx-y.mx);
 const pos=new Map(vars.map((v,i)=>[v.q,i]));
 const ends=vars.map(()=>[0n,[]]),memo=vars.map(()=>new Map()),suffix=new Array(vars.length+1);
 let outer=1n,initActive=initial;
 for(let j=0;j<facs.length;j++){
    const ps=facs[j].map(([q])=>pos.get(q)).filter(i=>i!==undefined), mask=1n<<BigInt(j);
    if(!ps.length){outer*=soft[j]-1n;initActive^=mask;continue;}
    const end=Math.max(...ps);
    ends[end][0]|=mask;
    ends[end][1].push([mask,soft[j]]);
 }
 suffix[vars.length]=1n;
 for(let i=vars.length-1;i>=0;i--){
   const v=vars[i],ct=new Map();
   suffix[i]=suffix[i+1]*BigInt(v.mx)*ends[i][1].reduce((a,[_m,w])=>a*w,1n);
   for(let r=0;r<v.mx;r++){
     let bad=0n;for(const [_j,m,d,a] of v.parts)if(r%d!==a)bad|=m;
     const keep=initial^bad;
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
   if(++nod>160000)throw new Error('bounded weighted BDD cap 160000');
   const [endBits,done]=ends[i],cand=new Map();
   for(const [keep,k] of vars[i].groups){
     const next=active&keep;
     let weight=k;
     for(const [mask,w] of done){
       weight*=w-Number(Boolean(next&mask))*1n;
       if(!weight)break;
     }
     if(!weight)continue;
     const live=next&(initial^endBits);
     cand.set(live,(cand.get(live)??0n)+weight);
   }
   let ans=0n;
   for(const [left,weight] of cand)ans+=weight*rec(i+1,left);
   cache.set(active,ans);
   return ans;
 }
 const remaining=outer*rec(0,initActive), g=bgcd(remaining,modulus);
 return {simple:cert.length,nod,privateFactors:pri,vars:vars.length,total:String(modulus),
         remaining:String(remaining),ratio:[String(remaining/g),String(modulus/g)],cert};
}
const raw=generate(12000), out={}, observed=JSON.parse(fs.readFileSync('crt-count-certificate.json','utf8'));
for(const name of [2000]){
 try{
  const filtered=initial.old.concat(initial.add,raw.filter(r=>r[0]<=name));
  const c=countWeighted(filtered);out[name]=c;
  const {cert,...s}=c;
  if(observed[name]) assert(BigInt(c.remaining)*BigInt(observed[name].total)
      <= BigInt(observed[name].remaining)*BigInt(c.total));
  fs.writeFileSync('crt-weighted-bounded-2000.json',JSON.stringify(out,null,2)+"\n");
  console.log(JSON.stringify({name,raw:filtered.length,...s}));
 }catch(e){if(!String(e).includes('bounded weighted BDD cap'))throw e;console.log(JSON.stringify({name,incomplete:String(e)}));}
}
assert(out[2000]);
`.replace("w-Number(Boolean(next&mask))*1n", "w-(next&mask?1n:0n)");
vm.runInNewContext(source.slice(0,end)+stage,{fs,require,console,process},{filename:'count_crt_weighted.js'});
