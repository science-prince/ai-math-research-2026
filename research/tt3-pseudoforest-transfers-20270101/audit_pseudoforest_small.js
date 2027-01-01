#!/usr/bin/env node
'use strict';
// Independent small-template census, canonicalization resumes by vertex extension.
const A=require('node:assert/strict'), I=n=>Array.from({length:n},(_,i)=>i);
const P=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24};
const idx=x=>31-Math.clz32(x),seq=n=>I(n).flatMap(a=>I(n).slice(a+1).map(b=>[a,b]));
const known=[1,1,1,2,4,12,56,456,6880];
function decode(n,code){
 const rows=new Uint16Array(n);
 for(const [j,[u,v]] of seq(n).entries())if((code>>j)&1)rows[u]|=1<<v;else rows[v]|=1<<u;
 return rows;
}
function canon(t){
 const n=t.length,Q=(1<<n)-1, pairs=seq(n), buckets=new Array(n).fill(0);
 for(const v of I(n))buckets[P(t[v])]|=1<<v;
 function refine(v){
   while(true){
     let h=[];
     for(const q of v){
       if(P(q)===1){h.push(q);continue;}
       const z=new Map();
       for(let b=q;b;b&=b-1){
         const w=b&-b, a=idx(w),finger=v.map(r=>P(t[a]&r)).reduce((x,y)=>x*(n+1)+y,0);
         z.set(finger,(z.get(finger)||0)|w);
       }
       for(const k of Array.from(z.keys()).sort((a,b)=>a-b))h.push(z.get(k));
     }
     if(h.length===v.length)return h;
     v=h;
   }
 }
 let best=Infinity;
 function f(part){
   part=refine(part);
   if(part.length===n){
      const w=part.map(idx);
      let u=0;
      for(const [j,[a,b]] of pairs.entries())if(t[w[a]]&(1<<w[b]))u|=1<<j;
      if(u<best)best=u;
      return;
   }
   let loc=-1,count=n+1;
   for(const [j,m] of part.entries())if(P(m)>1&&P(m)<count){loc=j;count=P(m)}
   for(let T=part[loc];T;T&=T-1){
      const q=T&-T;
      f(part.slice(0,loc).concat([q,part[loc]^q],part.slice(loc+1)));
   }
 }
 f(buckets.filter(x=>x));
 return best;
}
function next(n,D){
 const out=new Set(), E=seq(n);
 for(const u of D){
   const row=decode(n,u);
   for(let x=0;x<(1<<n);x++){
      const g=new Uint16Array(n+1);
      g[n]=x;
      for(let j=0;j<n;j++)g[j]=row[j]|(((x>>j&1)^1)<<n);
      out.add(canon(g));
   }
 }
 return out;
}
function solve(n,code){
 const row=decode(n,code),E=seq(n),all=(1<<E.length)-1,inc=E.map(()=>[]),I3=[];
 const ind=new Map(E.map(([a,b],i)=>[a*n+b,i]));
 function hit(m){
   if(P(m)>n)return false;
   const q=I(n),K=new Uint8Array(n).fill(1),N=new Uint8Array(n);
   function find(a){while(q[a]!==a)a=q[a];return a}
   for(let T=m;T;T&=T-1){
     let [u,v]=E[idx(T&-T)];u=find(u);v=find(v);
     if(u===v){N[u]++;if(N[u]>K[u])return false}
     else{q[v]=u;N[u]+=N[v]+1;K[u]+=K[v];if(N[u]>K[u])return false;}
   }
   return true;
 }
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
   const x=(row[a]>>b)&1,y=(row[b]>>c)&1,z=(row[c]>>a)&1;
   if(x===y&&y===z)continue;
   const bts=[ind.get(a*n+b),ind.get(a*n+c),ind.get(b*n+c)],w=bts.reduce((v,t)=>v|(1<<t),0);
   I3.push({w,t:[a,b,c]});
   for(const t of bts)inc[t].push(w);
 }
 const M=[], memo=new Set();let nodes=0;
 function search(L,F){
   nodes++;
   if(hit(L))return true;
   if(!hit(F))return false;
   const cnt=P(L),U=L&~F;
   if(cnt-(P(U)-P(U)%3)>n)return false;
   const k=L+F*(1<<E.length);
   // At n≤8 the two 28-bit words are combined as a string to avoid double precision loss.
   const sk=n<8?k:L+':'+F;
   if(memo.has(sk))return false;
   let a=-1,D=null;
   for(let T=U;T;T&=T-1){
      const i=idx(T&-T),D1=inc[i].filter(w=>(w&U)===w);
      if(!D||D1.length<D.length){a=i;D=D1;if(!D1.length)break;}
   }
   if(D){
    for(const m of D){M.push(m);if(search(L^m,F))return true;M.pop();}
    if(search(L,F|(1<<a)))return true;
   }
   memo.add(sk);return false;
 }
 const got=search(all,0);
 let H=all;
 for(const w of M){A.equal(H&w,w);H^=w;}
 if(got){
    A.ok(hit(H));
    const Pk=M.map(w=>I3.find(t=>t.w===w).t);
    for(const [a,b,c] of Pk)A.ok(new Set([(row[a]>>b)&1,(row[b]>>c)&1,(row[c]>>a)&1]).size===2);
    return {ok:true,pack:Pk,nodes,leave:P(H),mask:H};
 }
 return {ok:false,nodes};
}
let D=new Set([0]);const up=Number(process.argv[2]??8);
for(let n=1;n<=up;n++){
 if(n>1)D=next(n-1,D);
 A.equal(D.size,known[n]);
 let N=0,fc={},fail=[],witness=null;
 for(const c of D){
   const r=solve(n,c); N+=r.nodes;
   if(!r.ok){if(fail.length<4)fail.push(c);continue;}
   fc[r.leave]=(fc[r.leave]||0)+1;witness=r.pack;
 }
 console.log(JSON.stringify({n,classes:D.size,nodes:N,leaveHistogram:fc,fail,witness}));
}
