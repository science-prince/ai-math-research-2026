#!/usr/bin/env node
'use strict';
// Order-nine TT3 packings whose leave is a spanning 2-factor (a Hamiltonian cycle if possible).
const assert=require('node:assert/strict');
const L=Array.from({length:10},(_,n)=>Array.from({length:n},(_,i)=>i));
const EP=L.map(V=>V.flatMap(a=>V.slice(a+1).map(b=>[a,b])));
const POW=Array.from({length:40},(_,i)=>2**i);
const P=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24};
const idx=x=>31-Math.clz32(x);
const known=[1,1,1,2,4,12,56,456,6880,191536];
function decode(n,code){
 const rows=new Uint16Array(n), pairs=EP[n];
 for(let j=0;j<pairs.length;j++){
   const [u,v]=pairs[j];
   if(Math.floor(code/POW[j])%2)rows[u]|=1<<v;else rows[v]|=1<<u;
 }
 return rows;
}
function canon(t){
 const n=t.length,pairs=EP[n], D=n+1, buckets=new Array(n).fill(0);
 for(const v of L[n])buckets[P(t[v])]|=1<<v;
 function refine(v){
   while(true){
     const h=[];
     for(const q of v){
       if(!(q&(q-1))){h.push(q);continue;}
       const z=new Map();
       for(let b=q;b;b&=b-1){
         const w=b&-b, a=idx(w);let k=0;
         for(const r of v)k=k*D+P(t[a]&r);
         z.set(k,(z.get(k)||0)|w);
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
      for(let j=0;j<pairs.length;j++){const [a,b]=pairs[j];if(t[w[a]]&(1<<w[b]))u+=POW[j];}
      if(u<best)best=u;
      return;
   }
   let loc=-1,c=n+1;
   for(let j=0;j<part.length;j++){
     const m=part[j],d=P(m);
     if(d>1&&d<c){loc=j;c=d;}
   }
   for(let T=part[loc];T;T&=T-1){
      const q=T&-T;
      f(part.slice(0,loc).concat([q,part[loc]^q],part.slice(loc+1)));
   }
 }
 f(buckets.filter(x=>x));
 return best;
}
function next(n,D){
 const out=new Set();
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
const n=9, E=EP[n], ID=Array.from({length:n},()=>new Int8Array(n).fill(-1)), ALLLO=-1, ALLHI=(1<<(E.length-32))-1;
const EDGE=E.map(([u,v],i)=>[i<32?1<<i:0,i>=32?1<<(i-32):0]);
for(let i=0;i<E.length;i++){const [u,v]=E[i];ID[u][v]=ID[v][u]=i;}
const TRI=[];
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  const i=ID[a][b],j=ID[a][c],k=ID[b][c];
  TRI.push({a,b,c,ids:[i,j,k],lo:EDGE[i][0]|EDGE[j][0]|EDGE[k][0],hi:EDGE[i][1]|EDGE[j][1]|EDGE[k][1]});
}
const M30=[];
for(let m=0;m<512;m++)if(P(m)===3&&!(m&(((m<<1)|(m>>8))&511)))M30.push(m);
assert.equal(M30.length,30);
const DIS=M30.map(a=>M30.map((b,i)=>[b,i]).filter(([b])=>!(a&b)).map(([,i])=>i));

const VM=new Uint32Array(512), DM=new Uint32Array(512), MATCH_DIS=DIS.map(ds=>ds.reduce((z,i)=>z|1<<i,0)), F=new Int32Array(512), enc=(a,b)=>(a<<9)|b;
for(let g=0;g<512;g++)for(let i=0;i<M30.length;i++)if((g&M30[i])===M30[i]){
  VM[g]|=1<<i;DM[g]|=MATCH_DIS[i];
}
// The cycle-direction code has bit j=1 iff arc goes from position j to position j+1.
const GT=Array.from({length:512},()=>new Uint16Array(512)), BAD=[];
for(let d=0;d<512;d++){
 const gm=GT[d];
 for(let m=0;m<512;m++){
   const q=((m>>1)|(m<<8))&511, fw=m&~q, bw=q&~m;
   gm[m]=511^((d&fw)|((~d)&bw));
 }
 const list=[];
 for(let a=0;a<512;a++)for(let b=a;b<512;b++)if(!(VM[gm[a]]&DM[gm[b]]))list.push(enc(a,b));
 BAD.push(Uint32Array.from(list));
}

const two=[
 [[0,2,6],[0,3,5],[0,4,7],[1,3,7],[1,4,6],[1,5,8],[2,4,8],[2,5,7],[3,6,8]],
 [[0,2,5],[0,3,7],[0,4,6],[1,3,6],[1,4,8],[1,5,7],[2,4,7],[2,6,8],[3,5,8]]
];
for(const T of two){
 const S=new Set();
 for(const [a,b,c] of T)for(const [u,v] of [[a,b],[a,c],[b,c]]){assert.ok(![1,8].includes(v-u));assert.ok(!S.has(ID[u][v]));S.add(ID[u][v]);}
 assert.equal(S.size,27);   // Exactly the 27 edges of K9 minus the standard 9-cycle.
}
const TRIID=new Int8Array(729).fill(-1);
for(let i=0;i<TRI.length;i++){
 const {a,b,c}=TRI[i];
 for(const [x,y,z] of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])TRIID[81*x+9*y+z]=i;
}
const cycles=[], now=[0];
function mkMap(p){
 const low=new Uint16Array(32), high=new Uint16Array(16);
 for(let m=1;m<32;m++){const b=m&-m;low[m]=low[m^b]|(1<<p[idx(b)]);}
 for(let m=1;m<16;m++){const b=m&-m;high[m]=high[m^b]|(1<<p[5+idx(b)]);}
 return [low,high];
}
function mkCycle(R){
 if(!R){
   if(now[1]>=now[8])return;
   const W=now.slice(), p=W.map((_,i)=>W.indexOf(i));
   const [fol,fhi]=mkMap(p),[rol,rhi]=mkMap(W);
   const t=two.map(T=>{
     const mask=new Uint32Array(3);
     for(const [a,b,c] of T){const i=TRIID[81*W[a]+9*W[b]+W[c]];assert.ok(i>=0);mask[i>>>5]|=1<<(i&31);}
     return mask;
   });
   cycles.push({W,fol,fhi,rol,rhi,t0:t[0],t1:t[1]});
   return;
 }
 for(let w=R;w;w&=w-1){const b=w&-w;now.push(idx(b));mkCycle(R^b);now.pop();}
}
mkCycle(510);assert.equal(cycles.length,20160);
const cs=[0,69206528,4292864,1142948352,138510592,9732882944];
let x=323801;
const rand=()=>{x=(Math.imul(x,1664525)+1013904223)>>>0;return x;};
const permseed=Number(process.argv[5]??6123453);x=permseed;
for(let i=cycles.length-1;i>1;i--){const j=1+rand()%i;[cycles[i],cycles[j]]=[cycles[j],cycles[i]];}
const A=new Uint32Array(131328),G=new Uint16Array(512);
const s0=Array.from({length:32},(_,i)=>i),s1=Array.from({length:16},(_,i)=>i);
const as=TRI.map(q=>q.a),bs=TRI.map(q=>q.b),ds=TRI.map(q=>q.c);
function testC(code,lim,audit=false){
 const row=decode(n,code);
 let b0=0,b1=0,b2=0;
 for(let i=0;i<84;i++){
   const a=as[i],b=bs[i],c=ds[i],u=row[a]>>b&1,v=row[b]>>c&1,w=row[c]>>a&1;
   if(u!==v||v!==w)continue;
   if(i<32)b0|=1<<i;else if(i<64)b1|=1<<(i-32);else b2|=1<<(i-64);
 }
 let end=-1,examined=0,solves=0,evidence=0,scan=0,records=[];
 for(let k=0;k<cycCap;k++){
   const {W,fol,fhi,rol,rhi,t0,t1}=cycles[k];examined++;
   const j=((b0&t0[0])|(b1&t0[1])|(b2&t0[2]))?1:0;
   if(j&&((b0&t1[0])|(b1&t1[1])|(b2&t1[2])))continue;
   solves++;
   let d=0;
   for(let q=0;q<9;q++)if(row[W[q]]>>W[(q+1)%9]&1)d|=1<<q;
   const gm=GT[d];
   if(end<0){
     const B=BAD[d];end=B.length;
     for(let q=0;q<end;q++){const a=B[q]>>9,b=B[q]&511;A[q]=enc(rol[a&31]|rhi[a>>5],rol[b&31]|rhi[b>>5]);}
     evidence++;if(audit)records.push([k,j,d]);continue;
   }
   let out=0;scan+=end;
   if(end<130){
      for(let q=0;q<end;q++){
         const z=A[q],a=z>>9,b=z&511;
         if(!(VM[gm[fol[a&31]|fhi[a>>5]]]&DM[gm[fol[b&31]|fhi[b>>5]]]))A[out++]=z;
      }
   }else{
      for(let a=0;a<512;a++) G[a]=gm[fol[a&31]|fhi[a>>5]];
      for(let q=0;q<end;q++){const z=A[q];if(!(VM[G[z>>9]]&DM[G[z&511]]))A[out++]=z;}
   }
   if(out<end){evidence++;if(audit)records.push([k,j,d]);}
   end=out;if(!end)break;
 }
 return {missing:end<0?131328:end,examined,solves,evidence,scan,records};
}


const cycCap=20160;
const failureFixture=new Map([[127959556,127959556,[[464,464],[464,472],[472,472]]],[127959813,43077632516,[[464,464],[464,472],[472,472]]],[1008829450,36570169860,[[480,480],[480,496],[496,496]]],[1008829704,9726624260,[[480,480],[480,496],[496,496]]],[8969573381,25958617636,[[336,336],[336,338],[336,344],[336,346],[338,338],[338,344],[338,346],[344,344],[344,346],[346,346]]],[9726624517,43958502664,[[480,480],[480,488],[488,488]]],[36570170117,43958502410,[[480,480],[480,488],[488,488]]],[43077632773,43077632773,[[464,464],[464,472],[472,472]]],[11477812656,50591762964,[[352,352],[352,353],[352,368],[352,369],[353,353],[353,368],[353,369],[368,368],[368,369],[369,369]]],[26642552105,65527658501,[[424,424],[424,440],[424,488],[424,504],[440,440],[440,488],[440,504],[488,488],[488,504],[504,504]]],[10672505866,37516051720,[[480,480],[480,496],[496,496]]],[37516051466,37516051466,[[480,480],[480,496],[496,496]]],[1327532744,60284375330,[[400,400],[400,401],[400,408],[400,409],[401,401],[401,408],[401,409],[408,408],[408,409],[409,409]]],[10672506120,10672506120,[[480,480],[480,496],[496,496]]],[1157161475,35518882114,[[392,392],[392,394],[392,396],[392,398],[394,394],[394,396],[394,398],[396,396],[396,398],[398,398]]],[35549389637,43020742659,[[368,368],[368,376],[368,496],[368,504],[376,376],[376,496],[376,504],[496,496],[496,504],[504,504]]],[51405589785,65970210160,[[456,456],[456,472],[456,488],[456,504],[472,472],[472,488],[472,504],[488,488],[488,504],[504,504]]],[43075536608,60454900517,[[448,448],[448,449],[448,456],[448,457],[449,449],[449,456],[449,457],[456,456],[456,457],[457,457]]]].map(([c,t,P])=>[c,[t,P]]));
const eqEdge=(a,b)=>11*Math.min(a,b)+Math.max(a,b);
const witnessStats={witnessCycles:0,replayPairs:0,wholeLiteral:0,replayedBases:0};
const buf=new Uint8Array(121);
function auditOld(row,records,sample){
 const routes=[];
 for(const [k,j,d] of records){
   const W=cycles[k].W,C=W.map((a,i)=>[a,W[(i+1)%9]]);
   const T=two[j].map(U=>U.map(v=>W[v]));
   buf.fill(0);
   for(const [a,b,c] of T){
     let u=(row[a]>>b&1)+(row[a]>>c&1);
     let v=(row[b]>>a&1)+(row[b]>>c&1);
     let w=(row[c]>>a&1)+(row[c]>>b&1);
     assert.ok(u!==1||v!==1||w!==1);
     for(const [p,q] of [[a,b],[a,c],[b,c]]){const k=eqEdge(p,q);assert.equal(buf[k],0);buf[k]=1;}
   }
   let delta=0;
   for(let i=0;i<9;i++){const [a,b]=C[i],k=eqEdge(a,b);assert.equal(buf[k],0);buf[k]=1;delta|=(row[a]>>b&1)<<i;}
   assert.equal(delta,d);
   assert.equal(buf.reduce((a,b)=>a+b,0),36);
   witnessStats.witnessCycles++;
   if(!sample)continue;
   const M0=[];
   for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<9;k++){
      if(new Set([...C[i],...C[j],...C[k]]).size===6)M0.push([i,j,k]);
   }
   assert.equal(M0.length,30);
   const DIS0=M0.map(a=>M0.reduce((m,b,j)=>a.some(k=>b.includes(k))?m:m|(1<<j),0));
   const LL=new Int32Array(512),RR=new Int32Array(512);
   for(let m=0;m<512;m++){
     const good=C.map(([a,b])=>{
        const x=m>>a&1,y=row[a]>>b&1,z=(m>>b&1)^1;return x!==y||y!==z;
     });
     for(let z=0;z<M0.length;z++)if(M0[z].every(k=>good[k])){LL[m]|=1<<z;RR[m]|=DIS0[z];}
   }
   routes.push({T,C,M0,DIS0,LL,RR});
 }
 return routes;
}
function replay(row,routes,P){
 const bad=new Set(P.map(([a,b])=>(a<<9)|b));witnessStats.replayedBases++;
 for(let a=0;a<512;a++)for(let b=a;b<512;b++){
   const z=(a<<9)|b, hit=routes.find(s=>s.LL[a]&s.RR[b]);
   assert.equal(!!hit,!bad.has(z));witnessStats.replayPairs++;
   if(!hit||z%257)continue;
   const j=idx((hit.LL[a]&hit.RR[b])&-(hit.LL[a]&hit.RR[b])), m=hit.DIS0[j]&hit.LL[b],k=idx(m&-m);
   assert.ok(m);
   const T=hit.T.concat(hit.M0[j].map(i=>[...hit.C[i],9]),hit.M0[k].map(i=>[...hit.C[i],10]));
   const beats=(u,v)=>u===9?a>>v&1:u===10?b>>v&1:v===9?1-(a>>u&1):v===10?1-(b>>u&1):row[u]>>v&1;
   buf.fill(0);
   for(const [u,v,w] of T){
      const out=[beats(u,v)+beats(u,w),beats(v,u)+beats(v,w),beats(w,u)+beats(w,v)];
      assert.ok(out.some(x=>x===2)&&out.some(x=>x===0));
      for(const [a,b] of [[u,v],[u,w],[v,w]]){const k=eqEdge(a,b);assert.equal(buf[k],0);buf[k]=1;}
   }
   assert.equal(T.length,15);assert.equal(buf.reduce((a,b)=>a+b,0),45);assert.equal(buf[eqEdge(9,10)],0);
   witnessStats.wholeLiteral++;
 }
}

let D=new Set([0]); const tm=Date.now();
for(let n=2;n<=9;n++){D=next(n-1,D);assert.equal(D.size,known[n]);console.log(JSON.stringify({n,classes:D.size,time_s:(Date.now()-tm)/1000}));}
let seen=0,self=0,passed=0,missed=0,examined=0,scans=0,evidence=0,paired=0,numC=0,maxExaminedOK=0,largest=0,plainFailure=0;
const hash=require('node:crypto').createHash('sha256');
const ALLCODE=2**36-1, started=Date.now();
for(const code of D){
 const twin=canon(decode(n,ALLCODE-code));
 assert.ok(D.has(twin));
 if(twin<code)continue;self+=twin===code;seen++;
 const p=testC(code,cycCap,true);
 examined+=p.examined;scans+=p.scan;evidence+=p.evidence;numC+=p.solves;largest=Math.max(largest,p.missing);
 const mult=1+(twin!==code);const remaining=p.missing;
 const fixture=failureFixture.get(code);assert.equal(remaining,fixture?.[1]?.length??0);if(fixture)assert.equal(twin,fixture[0]);
 const sample=(seen%997===0)||!!fixture,old=decode(n,code),routes=auditOld(old,p.records,sample);
 if(sample)replay(old,routes,fixture?.[1]??[]);
 paired+=mult*(131328-remaining);
 hash.update([code,twin,p.examined,p.solves,p.evidence,remaining].join(',')+'\n');
 if(!remaining){passed++;maxExaminedOK=Math.max(maxExaminedOK,p.examined);}
 else{
   assert.equal(p.examined,20160);missed+=remaining;plainFailure+=mult;
   const pairs=Array.from(A.slice(0,remaining),z=>[Math.min(z>>9,z&511),Math.max(z>>9,z&511)]).sort(([a,b],[c,d])=>a-c||b-d);
   assert.equal(new Set(pairs.map(([a,b])=>enc(a,b))).size,remaining);assert.deepEqual(pairs,fixture[1]);
   console.log(JSON.stringify({code,twin,missing:remaining,solves:p.solves,pairs:pairs.slice(0,60)}));
 }
 if(seen%20000===0)console.log(JSON.stringify({progress:seen,failed:seen-passed,seconds:(Date.now()-started)/1000}));
}
assert.equal(2*seen-self,D.size);
console.log(JSON.stringify({baseClasses:D.size,representatives:seen,selfDual:self,passed,failed:seen-passed,plainFailure,examined,numC,scans,evidence,paired,totalPairs:D.size*131328,missed,maxExaminedOK,largest,result_sha256:hash.digest('hex'),census_s:(Date.now()-started)/1000,...witnessStats}));
