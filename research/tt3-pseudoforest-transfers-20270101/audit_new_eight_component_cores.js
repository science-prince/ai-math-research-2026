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
const cycleStd=Array.from({length:9},(_,a)=>[a,(a+1)%9]);
const shapes=[];
for(let t=0;t<2;t++){
 let rec=[];
 for(let r=0;r<9;r++){
   const [a,b,c]=two[t][r],high=(1<<a)|(1<<b)|(1<<c),E12=cycleStd.concat([[a,b],[a,c],[b,c]]);
   const ms=[];
   for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++){
      const V=new Set([...E12[i],...E12[j],...E12[k]]),mask=[...V].reduce((z,v)=>z|1<<v,0);
      if(V.size===6&&(mask&high)===high)ms.push({I:[i,j,k],mask,edgeMask:(1<<i)|(1<<j)|(1<<k)});
   }
   const C=[];
   for(let i=0;i<ms.length;i++)for(let j=0;j<ms.length;j++){
     const x=ms[i],y=ms[j],gap=511^(x.mask|y.mask);
     if(!(x.edgeMask&y.edgeMask)&&P(gap)===1)C.push({i,j,v:idx(gap),iso:idx((x.mask&y.mask)&~high)});
   }
   rec.push({r,high,E12,ms,C});
 }
 shapes.push(rec);
}


const noShapes=[];
for(let t=0;t<2;t++){
 const Q=[];
 for(let r=0;r<9;r++)for(let s=r+1;s<9;s++){
   const J=two[t][r].concat(two[t][s]);if(new Set(J).size!==6)continue;
   const high=J.reduce((z,v)=>z|1<<v,0), E12=cycleStd.concat([r,s].flatMap(r=>{const [a,b,c]=two[t][r];return [[a,b],[a,c],[b,c]];}));
   const ms=[];
   for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++)for(let l=k+1;l<15;l++){
      const I=[i,j,k,l],V=new Set(I.flatMap(i=>E12[i])),mask=[...V].reduce((z,v)=>z|1<<v,0);
      if(V.size===8&&(mask&high)===high)ms.push({I,mask,edgeMask:I.reduce((z,k)=>z|1<<k,0)});
   }
   const C=[];
   for(let i=0;i<ms.length;i++)for(let j=0;j<ms.length;j++){
     const x=ms[i],y=ms[j],gap=511^(x.mask|y.mask);
     if(!(x.edgeMask&y.edgeMask)&&gap===0)C.push({i,j,v:-1,iso:idx((x.mask&y.mask)&~high)});
   }
   Q.push({r,s,high,E12,ms,C});
 }
 noShapes.push(Q);
}
const N=11, B11=(1n<<2048n)-1n;
const bits=Array.from({length:N},(_,j)=>{let z=0n;for(let s=0;s<2048;s++)if(s>>j&1)z|=1n<<BigInt(s);return z;});
const FORB=bits.map(x=>bits.map(y=>x&~y));
const given=[[127959556,464,464],[127959556,464,472],[127959556,472,472],[127959813,464,464],[127959813,464,472],[127959813,472,472],[1008829450,480,480],[1008829450,480,496],[1008829450,496,496],[1008829704,480,480],[1008829704,480,496],[1008829704,496,496],[8969573381,336,336],[8969573381,336,338],[8969573381,336,344],[8969573381,336,346],[8969573381,338,338],[8969573381,338,344],[8969573381,338,346],[8969573381,344,344],[8969573381,344,346],[8969573381,346,346],[9726624517,480,480],[9726624517,480,488],[9726624517,488,488],[36570170117,480,480],[36570170117,480,488],[36570170117,488,488],[43077632773,464,464],[43077632773,464,472],[43077632773,472,472],[11477812656,352,352],[11477812656,352,353],[11477812656,352,368],[11477812656,352,369],[11477812656,353,353],[11477812656,353,368],[11477812656,353,369],[11477812656,368,368],[11477812656,368,369],[11477812656,369,369],[26642552105,424,424],[26642552105,424,440],[26642552105,424,488],[26642552105,424,504],[26642552105,440,440],[26642552105,440,488],[26642552105,440,504],[26642552105,488,488],[26642552105,488,504],[26642552105,504,504],[10672505866,480,480],[10672505866,480,496],[10672505866,496,496],[37516051466,480,480],[37516051466,480,496],[37516051466,496,496],[1327532744,400,400],[1327532744,400,401],[1327532744,400,408],[1327532744,400,409],[1327532744,401,401],[1327532744,401,408],[1327532744,401,409],[1327532744,408,408],[1327532744,408,409],[1327532744,409,409],[10672506120,480,480],[10672506120,480,496],[10672506120,496,496],[1157161475,392,392],[1157161475,392,394],[1157161475,392,396],[1157161475,392,398],[1157161475,394,394],[1157161475,394,396],[1157161475,394,398],[1157161475,396,396],[1157161475,396,398],[1157161475,398,398],[35549389637,368,368],[35549389637,368,376],[35549389637,368,496],[35549389637,368,504],[35549389637,376,376],[35549389637,376,496],[35549389637,376,504],[35549389637,496,496],[35549389637,496,504],[35549389637,504,504],[51405589785,456,456],[51405589785,456,472],[51405589785,456,488],[51405589785,456,504],[51405589785,472,472],[51405589785,472,488],[51405589785,472,504],[51405589785,488,488],[51405589785,488,504],[51405589785,504,504],[43075536608,448,448],[43075536608,448,449],[43075536608,448,456],[43075536608,448,457],[43075536608,449,449],[43075536608,449,456],[43075536608,449,457],[43075536608,456,456],[43075536608,456,457],[43075536608,457,457]];
const K=(a,b)=>N*Math.min(a,b)+Math.max(a,b);
function cycles11(E){
 const A=Array.from({length:N},()=>[]);
 for(const [a,b] of E){A[a].push(b);A[b].push(a);}
 assert.equal(E.length,10);assert.deepEqual(A.map(w=>w.length).sort(),[0,2,2,2,2,2,2,2,2,2,2]);
 let C=[],seen=new Set();
 for(let j=0;j<N;j++)if(A[j].length&&!seen.has(j)){
   let t=j,l=0;
   for(let p=-1;!seen.has(t);l++){seen.add(t);const k=A[t].find(k=>k!==p);p=t;t=k;}
   C.push(l);
 }
 return C.sort((a,b)=>a-b).join('+');
}
for(const RS of shapes.concat(noShapes))for(const S of RS)for(const c of S.C){
 const {i,j,v}=c;
 const M=S.ms[i],Q=S.ms[j],mask=M.edgeMask|Q.edgeMask;
 const L=S.E12.filter((_,j)=>!(mask>>j&1));if(c.v===-1)L.push([9,10]);
 for(const [k,r] of [[9,M],[10,Q]])for(let t=0;t<9;t++)if(t!==v&&!(r.mask>>t&1))L.push([k,t]);
 c.E=L;c.type=cycles11(L);
 c.match=[];
 for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let k=j+1;k<10;k++)if(new Set([...L[i],...L[j],...L[k]]).size===6)c.match.push([i,j,k]);
}

function orientationTable(type){
 const sizes=type.split("+").map(Number),E=[];
 let u=0;
 for(const m of sizes){for(let j=0;j<m;j++)E.push([u+j,u+(j+1)%m]);u+=m;}
 assert.equal(u,10);
 const M=[];
 for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let k=j+1;k<10;k++)
    if(new Set([...E[i],...E[j],...E[k]]).size===6)M.push((1<<i)|(1<<j)|(1<<k));
 const ok=new Uint8Array(1024),f=new Uint16Array(1024),b=new Uint16Array(1024);
 for(let U=0;U<1024;U++){
   ok[U]=+M.some(m=>(m&U)===m);
   for(let j=0;j<10;j++){
      const [a,c]=E[j],x=U>>a&1,y=U>>c&1;
      if(x&&!y)f[U]|=1<<j;if(!x&&y)b[U]|=1<<j;
   }
 }
 const R=new Uint8Array(1024);
 for(let d=0;d<1024;d++){
   let r=1;
   for(let U=0;U<1024;U++)if(!ok[1023^((d&f[U])|(~d&b[U]))]){r=0;break;}
   R[d]=r;
 }
 return R;
}
const robustType={};
for(const RS of shapes.concat(noShapes))for(const S of RS)for(const c of S.C){
 if(!robustType[c.type])robustType[c.type]=orientationTable(c.type);
 const A=Array.from({length:11},()=>[]);
 for(const [a,b] of c.E){A[a].push(b);A[b].push(a);}
 const W=[],seen=new Set();
 for(let u=0;u<11;u++)if(!seen.has(u)&&A[u].length){
   const D=[];
   for(let v=u,p=-1;!seen.has(v);){seen.add(v);const k=A[v].find(w=>w!==p);p=v;v=k;D.push([p,v]);}
   W.push(D);
 }
 W.sort((a,b)=>a.length-b.length);
 assert.equal(W.map(a=>a.length).join("+"),c.type);
 c.dir=W.flat();c.robust=robustType[c.type];
}
function bitsOut(row,a,b,from,to){
 if(from===9)return a>>to&1;
 if(from===10)return b>>to&1;
 if(to===9)return 1-(a>>from&1);
 if(to===10)return 1-(b>>from&1);
 return row[from]>>to&1;
}
function robustLiteral(row,ax,ay,W,c,xy=0){
 const V=[...W,9,10],F=c.E.map(([a,b])=>(a===9&&b===10?xy:bitsOut(row,ax,ay,V[a],V[b]))?FORB[V[a]][V[b]]:FORB[V[b]][V[a]]);
 let bad=B11;
 for(const [i,j,k] of c.match){
   bad&=F[i]|F[j]|F[k];
   if(!bad)return true;
 }
 return false;
}

function robust(row,ax,ay,W,c,xy=0){
 let d=0;
 for(let j=0;j<10;j++){
   const [a,b]=c.dir[j],u=a<9?W[a]:a,v=b<9?W[b]:b;
   const direction=(u===9&&v===10)?xy:(u===10&&v===9)?(xy^1):bitsOut(row,ax,ay,u,v);
   d|=direction<<j;
 }
 return Boolean(c.robust[d]);
}
function checkPseudoforest(row,a,b,shape,V){
 const {j,S,c}=shape, X=S.ms[c.i],Y=S.ms[c.j];
 const old=two[j].filter((_,i)=>i!==S.r&&i!==S.s).map(T=>T.map(i=>V[i]));
 const single=[9,10].flatMap((x,side)=>(side?Y:X).I.map(k=>[...S.E12[k].map(i=>V[i]),x]));if(c.v>=0)single.push([9,10,V[c.v]]);
 const full=[...old,...single];
 if(c.v>=0)assert.equal(((a^b)>>V[c.v])&1,0);assert.equal(full.length,15);
 const edges=new Set(),leave=[];
 function out(u,v){if((u===9&&v===10)||(u===10&&v===9))return +(u===9);return bitsOut(row,a,b,u,v);}
 for(const [x,y,z] of full){
   const o=[out(x,y),out(y,z),out(z,x)];assert.ok(new Set(o).size===2);
   for(const [a,b] of [[x,y],[x,z],[y,z]]){const k=K(a,b);assert.ok(!edges.has(k));edges.add(k);}
 }
 for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)if(!edges.has(K(a,b)))leave.push([a,b]);
 assert.equal(c.type,cycles11(leave));
 const expect=c.E.map(([a,b])=>K(a<9?V[a]:a,b<9?V[b]:b));
 assert.deepEqual(new Set(expect),new Set(leave.map(([a,b])=>K(a,b))));
 return {full,leave,C:V,cycleType:c.type};
}
function go(code,a,b,mode,lim){
 const row=decode(n,code);let C0=0,C1=0,C2=0;
 for(const [i,t] of TRI.entries()){
   const {a,b,c}=t, u=row[a]>>b&1,v=row[b]>>c&1,w=row[c]>>a&1;if(u!==v||v!==w)continue;
   if(i<32)C0|=1<<i;else if(i<64)C1|=1<<(i-32);else C2|=1<<(i-64);
 }
 let loops=0,valid=0,all=0,hasPseudo=false,hasConnected=false,first=null;
 for(let i=0;i<lim;i++){
   loops++;
   const {W,t0,t1}=cycles[i];
   const ok0=!((C0&t0[0])|(C1&t0[1])|(C2&t0[2])),ok1=!((C0&t1[0])|(C1&t1[1])|(C2&t1[2]));
   if(!ok0&&!ok1)continue;
   valid++;
   const G0=W.map(u=>a>>u&1),G1=W.map(u=>b>>u&1);
   const agree=G0.reduce((g,v,j)=>g|+(v===G1[j])<<j,0);
   const good=(G,EE)=>EE.reduce((z,[p,q],i)=>{
      const u=G[p],v=row[W[p]]>>W[q]&1,w=1-G[q];return z|+((u!==v)||(v!==w))<<i;
   },0);
   const GA=good(G0,cycleStd),GB=good(G1,cycleStd);

   for(let j=0;j<2;j++)if(j?ok1:ok0){
     for(const [shapeKind,RS] of [[1,shapes[j]],[2,noShapes[j]]]){
       if(shapeKind===1&&!agree)continue;
       for(const S of RS){
         const EA=GA|(good(G0,S.E12.slice(9))<<9),EB=GB|(good(G1,S.E12.slice(9))<<9);

         let XL=0,XR=0;
         for(let k=0;k<S.ms.length;k++){const m=S.ms[k].edgeMask;if((m&EA)===m)XL|=1<<k;if((m&EB)===m)XR|=1<<k;}
         if(!XL||!XR)continue;
         for(const c of S.C)if((XL>>c.i&1)&&(XR>>c.j&1)&&(c.v===-1||(agree>>c.v&1))){
           all++;hasPseudo=true;hasConnected||=c.type==='10';
           if(mode==='robust'&&(!robust(row,a,b,W,c,0)||(shapeKind===2&&!robust(row,a,b,W,c,1))))continue;
           if(mode==='10'&&c.type!=='10')continue;
           if(mode==='robust'){
             assert.equal(robustLiteral(row,a,b,W,c,0),true);
             if(shapeKind===2)assert.equal(robustLiteral(row,a,b,W,c,1),true);
           }
           return {pass:true,loops,valid,all,hasPseudo,hasConnected,certificate:checkPseudoforest(row,a,b,{j,S,c},W),witness:{j,S,c,W,k:i,shapeKind}};
         }
       }
     }
   }

 }
 return {pass:false,loops,valid,all,hasPseudo,hasConnected};
}

const BIG512=(1n<<512n)-1n, ONE=Array.from({length:512},(_,i)=>1n<<BigInt(i)), UPPER=ONE.map(z=>BIG512^(z-1n));
function runAll(code, cap, lim, robustMode){
 const row=decode(n,code), U=UPPER.slice(), active=new Set(U.map((_,i)=>i)), failure=[],archive=[];
 let nc=0, loops=0,maxl=0,counted=0;
 while(active.size&&nc<cap){
   const a=active.values().next().value, constBit=U[a]&-U[a], b=constBit.toString(2).length-1;
   const z=go(code,a,b,robustMode?'robust':'any',lim);
   loops+=z.loops;maxl=Math.max(maxl,z.loops);
   if(!z.pass){failure.push([a,b,z]);break;}
   nc++;

   const {j,S,c,W,k,shapeKind}=z.witness, T=[S.ms[c.i],S.ms[c.j]];
   const pivot=shapeKind===1, bound=pivot?8:2;
   const free=T.map(M=>L[9].filter(v=>v!==c.v&&!(M.mask>>v&1)));
   assert.ok(free.every(q=>q.length===(pivot?2:1)));
   const masks=[[],[]].map(()=>Array.from({length:bound},()=>[]));
   for(let q=0;q<2;q++){
     const E=T[q].I.map(i=>S.E12[i].map(v=>W[v]));
     for(let m=0;m<512;m++){
       const good=E.every(([u,v])=>{const r=m>>u&1,s=row[u]>>v&1,t=1-(m>>v&1);return r!==s||s!==t;});
       if(!good)continue;
       const g=pivot?(m>>W[c.v]&1)|((m>>W[free[q][0]]&1)<<1)|((m>>W[free[q][1]]&1)<<2):(m>>W[free[q][0]]&1);
       masks[q][g].push(m);
     }
     assert.ok(masks[q].every(x=>x.length===(pivot?27:81)));
   }
   const M=masks.map(Q=>Q.map(L=>L.reduce((z,a)=>z|ONE[a],0n)));
   const B=[Array(bound).fill(0n),Array(bound).fill(0n)];let rect=0;
   for(let s=0;s<bound;s++)for(let t=pivot?s%2:0;t<bound;t+=pivot?2:1){
     if(robustMode){
       const m=bitsProfile(s,free[0]), n=bitsProfile(t,free[1]);if(!robust(row,m,n,W,c,0)||(!pivot&&!robust(row,m,n,W,c,1)))continue;
     }
     rect++;B[0][s]|=M[1][t];B[1][t]|=M[0][s];
   }
   function bitsProfile(g,free){return pivot?((g>>1&1)<<W[free[0]])|((g>>2&1)<<W[free[1]]):(g<<W[free[0]]);}
   let moved=0;
   for(let q=0;q<2;q++)for(let g=0;g<bound;g++)if(B[q][g])for(const a of masks[q][g]){
     const v=U[a]&~B[q][g];
     if(U[a]===v)continue;
     moved++;U[a]=v;if(!v)active.delete(a);
   }
   assert.ok(moved>0);assert.equal(U[a]&ONE[b],0n);
   archive.push({a,b,k,j,kind:shapeKind,r:S.r,s:S.s,i:c.i,q:c.j,v:c.v,type:c.type,rect,moved,p:z.certificate.full});
 }
 let left=0;
 for(const a of active)for(let V=U[a];V;V&=V-1n)left++;
 return {code,robustMode,passed:!active.size,cert:nc,loops,maxl,left,failure,archive};
}

function strong(row){
 const n=row.length,all=(1<<n)-1;
 for(let a=0;a<n;a++){
   let S=1<<a;
   for(;;){
      let U=S;for(let q=S;q;q&=q-1)U|=row[idx(q&-q)];
      if(U===S)break;S=U;
   }
   if(S!==all)return false;
 }
 return true;
}
function getSCCFamily(k){
 let D=new Set([0]);const strongs=new Map([[1,[0]]]);
 for(let n=2;n<=k;n++){
   D=next(n-1,D);assert.equal(D.size,known[n]);
   strongs.set(n,[...D].filter(t=>strong(decode(n,t))));
 }
 assert.equal(strongs.get(2)?.length,0);
 assert.equal(strongs.get(3)?.length,1);
 assert.equal(strongs.get(4)?.length,1);
 if(k>=5)assert.equal(strongs.get(5)?.length,6);
 const A=new Set();
 function compose(components,total){
   if(total===9){
     let R=[],ss=[];
     for(const [n,t] of components){const row=decode(n,t);for(let j=0;j<n;j++)R.push([row[j],ss.length,R.length-j,j]);ss.push(n);}
     const W=new Uint16Array(9);
     for(let a=0;a<9;a++)for(let b=0;b<9;b++)if(a!==b){
       const X=R[a],Y=R[b];
       if(X[1]===Y[1]?!!(X[0]>>Y[3]&1):X[1]<Y[1])W[a]|=1<<b;
     }
     A.add(canon(W));return;
   }
   for(const [n,types] of strongs)if(total+n<=9)for(const t of types)compose(components.concat([[n,t]]),total+n);
 }
 compose([],0);
 const all=2**36-1,reo=[...A].sort((a,b)=>a-b).filter(c=>{const t=canon(decode(9,all-c));assert.ok(A.has(t));return c<=t;});
 return {all:A.size,reo,strongCounts:Object.fromEntries([...strongs].map(([n,t])=>[n,t.length]))};
}
const mode=process.argv[8]??'scc4',cap=Number(process.argv[3]??6500),lim=Number(process.argv[4]??20160);
const only=mode==='scc8only',max=only?8:(Number(mode.replace('scc',''))||4),H=getSCCFamily(max);
if(only){const P=new Set(getSCCFamily(7).reo);H.reo=H.reo.filter(t=>!P.has(t));assert.equal(H.reo.length,6008);}
const count=Number(process.argv[6]??H.reo.length),start=Number(process.argv[7]??0);const use=H.reo.slice(start,start+count);
console.log(JSON.stringify({mode,classes:H.all,representatives:H.reo.length,strongCounts:H.strongCounts,range:[start,start+use.length]}));
let ct=0, mc=0, loop=0, maxLoop=0, C=0;
const dig=require('node:crypto').createHash('sha256');
for(const x of use){
 const P=runAll(x,cap,lim,true);
 ct+=P.passed;mc=Math.max(mc,P.cert);loop+=P.loops;maxLoop=Math.max(maxLoop,P.maxl);C+=P.cert;
 if(P.passed)dig.update(P.archive.map(j=>JSON.stringify(j)).join('\n')+'\n');
 else console.log(JSON.stringify({...P,archive:P.archive.slice(0,2)}));
}
console.log(JSON.stringify({tested:use.length,passed:ct,maxCertificatesPerBase:mc,totalGeometry:C,totalCyclesSearched:loop,maxLoopsForOnePair:maxLoop,sha256:dig.digest('hex'),fullyCoveredSlice:use.length===H.reo.length&&ct===H.reo.length}));
