#!/usr/bin/env node
'use strict';
// Order-nine TT3 packings whose leave is a spanning 2-factor (a Hamiltonian cycle if possible).
const assert=require('node:assert/strict');
const L=Array.from({length:11},(_,n)=>Array.from({length:n},(_,i)=>i));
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
function twoFact(lo,hi){
 const R=new Uint16Array(n),deg=new Uint8Array(n);
 function add(i){const [a,b]=E[i];R[a]|=1<<b;R[b]|=1<<a;deg[a]++;deg[b]++;}
 for(let W=lo;W;W&=W-1)add(idx(W&-W));
 for(let W=hi;W;W&=W-1)add(32+idx(W&-W));
 assert.ok(deg.every(x=>x===2));
 let sizes=[],visited=0;
 for(let i=0;i<n;i++)if(!(visited>>i&1)){
   let w=0,Q=1<<i;
   while(Q){const b=Q&-Q,j=idx(b);Q^=b;if(visited&b)continue;visited|=b;w++;Q|=R[j]&~visited;}
   sizes.push(w);
 }
 return sizes.sort((a,b)=>a-b);
}
function search(code,connected,onLeaf=null,limit=Infinity){
 const row=decode(n,code), per=E.map(()=>[]);
 for(const t of TRI){
   const {a,b,c}=t,u=(row[a]>>b)&1,v=(row[b]>>c)&1,w=(row[c]>>a)&1;
   if(u===v&&v===w)continue;
   for(const i of t.ids)per[i].push(t);
 }
 const deg=new Uint8Array(n).fill(n-1),fd=new Uint8Array(n),pack=[],memo=new Set();
 let nodes=0,leave=null;
 function walk(l,h,fl,fh){
   nodes++;
   if(nodes>limit)return false;
   if(pack.length===9){
     const sizes=twoFact(l,h);
     if(!connected||sizes.length===1){if(onLeaf&&!onLeaf(l,h,pack))return false;leave=sizes;return true;}
     return false;
   }
   const UL=l&~fl,UH=h&~fh;
   if(P(UL)+P(UH)<3*(9-pack.length))return false;
   let best=null,edge=-1,forcing=false;
   // Auditing certificates below does not use this branching logic.
   function test(j){
     const [a,b]=E[j], force=fd[a]===2||fd[b]===2, D=[];
     if(forcing&&!force)return;
     if(deg[a]===2||deg[b]===2){
       if(force){best=[];forcing=true;edge=j;return}
     }else for(const q of per[j]){
       if((q.lo&UL)===q.lo&&(q.hi&UH)===q.hi&&deg[q.a]>2&&deg[q.b]>2&&deg[q.c]>2){
          D.push(q);
          if(best&&force===forcing&&D.length>=best.length)break;
       }
     }
     if(!best||force&&!forcing||force===forcing&&D.length<best.length){edge=j;best=D;forcing=force;}
   }
   for(let w=UL;w;w&=w-1){test(idx(w&-w));if(forcing&&best?.length===0)return false;}
   for(let w=UH;w;w&=w-1){test(32+idx(w&-w));if(forcing&&best?.length===0)return false;}
   if(edge<0)return false;
   const key=l+','+h+','+fl+','+fh;if(memo.has(key))return false;
   for(const t of best){
      if(nodes>limit)return false;
      const {a,b,c}=t;
      deg[a]-=2;deg[b]-=2;deg[c]-=2;pack.push(t);
      if(walk(l^t.lo,h^t.hi,fl,fh))return true;
      pack.pop();deg[a]+=2;deg[b]+=2;deg[c]+=2;
   }
   if(!forcing){
      const [a,b]=E[edge], [x,y]=EDGE[edge];
      fd[a]++;fd[b]++;
      if(walk(l,h,fl|x,fh|y))return true;
      fd[a]--;fd[b]--;
   }
   memo.add(key);return false;
 }
 const ok=walk(ALLLO,ALLHI,0,0);
 if(ok){
   let l=ALLLO,h=ALLHI;
   for(const t of pack){
      assert.equal(t.lo&l,t.lo);assert.equal(t.hi&h,t.hi);
      const {a,b,c}=t;const d=[(row[a]>>b)&1,(row[b]>>c)&1,(row[c]>>a)&1];assert.equal(new Set(d).size,2);
      l^=t.lo;h^=t.hi;
   }
   assert.deepEqual(twoFact(l,h),leave);
   if(connected)assert.deepEqual(leave,[9]);
 }
 return {ok,nodes,leave,pack:pack.map(t=>[t.a,t.b,t.c]),timed:nodes>limit};
}

// The live bitsets below represent all 512 choices of x's out-neighbour set.
const ALL=(1n<<512n)-1n,MASK=Array.from({length:n},(_,r)=>{
 let q=0n;for(let i=0;i<512;i++)if(i>>r&1)q|=1n<<BigInt(i);return q;
});
const GOOD=E.map(([a,b])=>[ALL^(MASK[b]&~MASK[a]),ALL^(MASK[a]&~MASK[b])]);
function Vcyc(l,h){
  const adj=L[n].map(()=>[]);
  function push(i){const [a,b]=E[i];adj[a].push(b);adj[b].push(a);}
  for(let T=l;T;T&=T-1)push(idx(T&-T));
  for(let T=h;T;T&=T-1)push(32+idx(T&-T));
  const C=[0];
  while(C.length<n){const a=C.at(-1),p=C.at(-2), b=adj[a].find(x=>x!==p);assert.ok(!C.includes(b));C.push(b);}
  assert.ok(adj[0].includes(C.at(-1)));return C;
}
function attach(code,lim=6000){
 const row=decode(n,code),w=E.map(([a,b],i)=>GOOD[i][(row[a]>>b)&1]);
 let missing=ALL,cycles=0,last=null;const seen=new Set();
 function leaf(l,h,p){
   const key=(l>>>0)+2**32*h;
   if(seen.has(key))return false;
   seen.add(key);
   const C=Vcyc(l,h),idx=C.map((a,i)=>ID[a][C[(i+1)%n]]);
   let cover=0n;
   for(let r=0;r<3;r++)cover|=w[idx[r]]&w[idx[r+3]]&w[idx[r+6]];
   if(missing&cover){
      let q=ALLLO,z=ALLHI;
      for(const t of p){assert.equal(q&t.lo,t.lo);assert.equal(z&t.hi,t.hi);q^=t.lo;z^=t.hi;
        const {a,b,c}=t;const x=(row[a]>>b)&1,y=(row[b]>>c)&1,d=(row[c]>>a)&1;assert.ok(x!==y||y!==d);}
      assert.equal(q,l);assert.equal(z,h);
      last=[C,p.map(a=>[a.a,a.b,a.c])];cycles++;
   }
   missing&=~cover;
   return missing===0n;
 }
 const sol=search(code,true,leaf,lim);
 assert.equal(sol.ok,missing===0n);
 return {missing,cycles,nodes:sol.nodes,capped:sol.timed,seen:seen.size,last};
}
function minDeletions(full=false){
 let D=new Set([0]);
 for(let n=1;n<=9;n++){if(n>1)D=next(n-1,D);assert.equal(D.size,known[n]);if(full||n===9)console.log(JSON.stringify({canon:n,size:D.size}));}
 return D;
}
function targets(mode,z){
 if(mode==='all')return [...minDeletions()];
 if(mode==='spectral'){
   const D=minDeletions();
   const a=Array.from(D);
   return Array.from({length:z},(_,i)=>a[Math.floor(i*a.length/z)]);
 }
 const out=new Set();let x=271828;
 const rand=()=>{x=(Math.imul(x,1664525)+1013904223)>>>0;return x;};
 for(let j=0;j<z;j++)out.add(rand()+POW[32]*(rand()>>>28));
 // Balanced cyclic base types (including uniformly transitive/cyclic interiors).
 for(let q=0;q<8;q++){
   let x=0;
   for(const [i,[a,b]] of E.entries()){
     const u=Math.floor(a/3),v=Math.floor(b/3),d=a%3,e=b%3;
     if(u===v?(!(q>>u&1)||!(d===0&&e===2)):(u+1)%3===v)x+=POW[i];
   }
   out.add(x);
 }
 return [...out];
}


const CASES=[[0,504],[69206528,500],[4292864,504],[1142948352,500],[138510592,504],[9732882944,500]];
function finish(code,mask){
 const row=decode(n,code), okEdge=E.map(([a,b])=>row[a]&(1<<b)?!((mask>>a&1)&&!(mask>>b&1)):!((mask>>b&1)&&!(mask>>a&1)));
 const inc=E.map(()=>[]);
 for(const t of TRI){const {a,b,c}=t,u=(row[a]>>b)&1,v=(row[b]>>c)&1,w=(row[c]>>a)&1;if(u===v&&v===w)continue;for(const h of t.ids)inc[h].push(t);}
 let loops=0,nodes=0,attempted=0,found=null, memo=new Set(),packed=[];
 function cover(l,h){
    nodes++;
    if(!l&&!h)return true;
    const key=(l>>>0)+POW[32]*h; if(memo.has(key))return false;
    let best=null;
    function at(i){const D=inc[i].filter(t=>(t.lo&l)===t.lo&&(t.hi&h)===t.hi);if(!best||D.length<best.length)best=D;}
    for(let T=l;T;T&=T-1){at(idx(T&-T));if(!best.length){memo.add(key);return false;}}
    for(let T=h;T;T&=T-1){at(32+idx(T&-T));if(!best.length){memo.add(key);return false;}}
    for(const t of best){packed.push(t);if(cover(l^t.lo,h^t.hi))return true;packed.pop();}
    memo.add(key);return false;
 }
 const C=[0];
 function cyc(R){
   if(!R){
      if(C[1]>=C.at(-1))return false;loops++;
      const ids=C.map((u,i)=>ID[u][C[(i+1)%n]]);
      let r=0;while(r<3&&!(okEdge[ids[r]]&&okEdge[ids[r+3]]&&okEdge[ids[r+6]]))r++;
      if(r===3)return false;
      attempted++;
      let l=ALLLO,h=ALLHI;
      for(const i of ids){l^=EDGE[i][0];h^=EDGE[i][1];}
      if(!cover(l,h))return false;
      const P=packed.map(t=>[t.a,t.b,t.c]);assert.equal(P.length,9);
      for(const i of [r,r+3,r+6])P.push([C[i],C[(i+1)%n],n]);
      verify(code,mask,P);
      found={cycle:C.slice(),residue:r,pack:P};return true;
   }
   for(let W=R;W;W&=W-1){const b=W&-W;C.push(idx(b));if(cyc(R^b))return true;C.pop();}
   return false;
 }
 cyc(510);
 return {code,mask,loops,nodes,attempted,found};
}
function verify(code,mask,P){
 const row=decode(n,code), take=new Set(), E10=EP[10], S=(a,b)=>10*Math.min(a,b)+Math.max(a,b);
 function out(a,b){return a===n?(mask>>b)&1:b===n?1-((mask>>a)&1):(row[a]>>b)&1;}
 for(const [a,b,c] of P){
  const x=out(a,b),y=out(b,c),z=out(c,a);assert.ok(x!==y||y!==z);
  for(const [u,v] of [[a,b],[a,c],[b,c]]){const k=S(u,v);assert.ok(!take.has(k));take.add(k);}
 }
 const adj=L[9].concat([9]).map(()=>[]);
 for(const [a,b] of E10)if(!take.has(S(a,b))){adj[a].push(b);adj[b].push(a);}
 const Q=[0], seen=new Set(Q);
 for(let j=0;j<Q.length;j++)for(const v of adj[Q[j]])if(!seen.has(v)){seen.add(v);Q.push(v);}
 assert.equal(Q.length,10);assert.equal(take.size,36);assert.ok(adj.every(x=>x.length===1||x.length===3));
}
let done=0;
for(const [c,m] of CASES){const z=finish(c,m);done+=!!z.found;console.log(JSON.stringify(z));}
console.log(JSON.stringify({done,all:CASES.length}));
