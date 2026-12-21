"use strict";
const assert = require("assert");
const pc = n => {let s=0; for(;n;n&=n-1) ++s; return s;};
function binomSets(a,k){
  if(k===0) return [[]];
  if(k>a.length) return [];
  return a.flatMap((x,i)=>binomSets(a.slice(i+1),k-1).map(y=>[x,...y]));
}
function graphTables(n){
  const V=Array.from({length:n},(_,i)=>i);
  const P=binomSets(V,2);
  const idx=Array.from({length:n},()=>Array(n).fill(0));
  P.forEach(([u,v],i)=>idx[u][v]=idx[v][u]=2**i);
  const mask=s=>s.reduce((m,x)=>m|(1<<x),0);
  const inside=s=>binomSets(s,2).reduce((m,[x,y])=>m|idx[x][y],0);
  const bySize=Array.from({length:n+1},(_,k)=>binomSets(V,k)
    .map(v=>({v,m:mask(v),edges:inside(v)})));
  const tri=bySize[3];
  const pp=[];
  for(const A of (bySize[4]??[])) pp.push(A.edges);
  for(const T of tri) for(const P of bySize[2])
    if(!(T.m&P.m)) pp.push(T.edges|P.edges);
  for(let i=0;i<P.length;i++) for(let j=i+1;j<P.length;j++)
    for(let k=j+1;k<P.length;k++){
      const W=[...P[i],...P[j],...P[k]];
      if(new Set(W).size===6) pp.push(idx[P[i][0]][P[i][1]]|idx[P[j][0]][P[j][1]]|idx[P[k][0]][P[k][1]]);
    }
  const edge=(m,u,v)=>((m&idx[u][v])!==0);
  const neighbor=(m,u)=>V.reduce((d,v)=>edge(m,u,v)?d|(1<<v):d,0);
  const Ilist=(g,size)=>bySize[size].filter(I=>(g&I.edges)===0);
  function literalPacket(g,I,J){
    for(const W of binomSets(J,3)){
      const [x,y,z]=W;
      const S1=I.filter(u=>edge(g,u,x)), S2=I.filter(u=>edge(g,u,y)), S3=I.filter(u=>edge(g,u,z));
      const xy=edge(g,x,y),xz=edge(g,x,z),yz=edge(g,y,z);
      for(const p of S1) for(const q of S2){
        if(p===q&&!xy) continue;
        for(const r of S3){
          if((p!==r||xz)&&(q!==r||yz)) return true;
        }
      }
    }
    return false;
  }
  return {V,P,idx,bySize,pp,edge,neighbor,Ilist,literalPacket};
}
let total=0, anchored=0, c5s=0, covers=0;
for(let n=3;n<=7;n++){
  const {V,P,idx,bySize,pp,edge,neighbor,Ilist,literalPacket}=graphTables(n);
  let checked=0, anchored0=0, cycles=0, repaired=0;
  for(let g=0,end=2**P.length;g<end;g++){
    ++checked;
    // For a would-be cover of size at most two, deleting two vertices
    // witnesses an independent set of n-2 vertices.
    const bks=Ilist(g,n-2).length===0;
    if(n>=5 && bks && !pp.some(e=>(g&e)===e)){
      ++cycles;
      const ds=V.map(v=>pc(neighbor(g,v)));
      assert.equal(ds.filter(d=>d===2).length,5);
      assert(ds.every(d=>d===0 || d===2));
      assert.equal(pc(g),5);
      assert(bySize[3].every(c=>(g&c.edges)!==c.edges));
    }
    if(n>=6){
      let size=n-3, I0=Ilist(g,size);
      if(I0.length && Ilist(g,size+1).length===0 && pp.some(e=>(g&e)===e)){
        for(const I of I0){
          ++anchored0;
          assert(literalPacket(g,I.v,V.filter(v=>!(I.m&(1<<v)))));
        }
      }
      // At n=7, also α(F)=3 allows four available extras.
      if(n===7 && I0.length===0 && pp.some(e=>(g&e)===e)){
        for(const I of Ilist(g,3)){
          ++anchored0;
          assert(literalPacket(g,I.v,V.filter(v=>!(I.m&(1<<v)))));
        }
      }
    }
    if(n<=6 && n>=4){
      const ns=V.map(u=>neighbor(g,u));
      for(const [p,q] of P){
        if(!edge(g,p,q)) continue;
        const T=V.filter(x=>x!==p&&x!==q);
        const ge=binomSets(T,2).filter(([u,v])=>!edge(g,u,v));
        if(!ge.length || ge.some(([u,v])=>pc(ns[u]|ns[v])>1)) continue;
        ++repaired;
        assert(!bks);
      }
    }
  }
  console.log({n,graphs:checked,anchorBindings:anchored0,deficitTwoCycles:cycles,localCoverInputs:repaired});
  total+=checked;anchored+=anchored0;c5s+=cycles;covers+=repaired;
}
const C5=Array.from({length:5},(_,i)=>[i,(i+1)%5].sort().join("-"));
const ps=w=>[C5[(w+1)%5],C5[(w+3)%5]];
for(let u=0;u<5;u++) for(let v=0;v<5;v++){
  const adj=((u+5-v)%5===1)||((v+5-u)%5===1);
  assert.equal(ps(u).every(x=>!ps(v).includes(x)),adj);
}
let nset=0;
for(let A=1;A<32;A++) for(let B=1;B<32;B++){
  const z=(m)=>Array.from({length:5},(_,i)=>i).filter(x=>m&(1<<x));
  if(z(A).some(u=>z(B).some(v=>ps(u).some(x=>ps(v).includes(x))))) continue;
  nset++;
  assert(Math.min(pc(A),pc(B))===1 && Math.max(pc(A),pc(B))<=2);
}
console.log({total,anchored,c5s,covers,cyclePairs:25,blockerSetPairs:nset});

function actualDefect(pairs, fresh){
  const affected=new Set(fresh.flat());
  assert.equal(affected.size,fresh.flat().length);
  return pairs.filter(pair=>pair.every(v=>!affected.has(v))).length
    +fresh.reduce((n,C)=>n+C.length-1,0);
}
let minCoverFixtures=0,touchedFixtures=0,threeCycles=0,shortPaths=0;
for(const n of [6,7,8]){
  const {V,P,idx,bySize,edge}=graphTables(n);
  const pairs=[[0,1],[2,3]], base=idx[0][1]|idx[2][3], w=4;
  const may=P.filter(([u,v])=>u<4&&!(base&idx[u][v])).map(([u,v])=>idx[u][v]);
  const bigger=bySize[n-3];
  for(let k=0;k<2**may.length;k++){
    let g=base;
    for(let j=0;j<may.length;j++) if(k&(1<<j)) g|=may[j];
    if(bigger.some(I=>(I.edges&g)===0)) continue;
    ++minCoverFixtures;
    for(const [x,y] of [[0,1],[1,0],[2,3],[3,2]]) if(edge(g,w,x)){
      ++touchedFixtures;
      const z=V.find(v=>v>=4&&edge(g,y,v));
      assert.notEqual(z,undefined);
      const C=z===w? [[w,x,y]] : [[w,x],[y,z]];
      if(z===w) ++threeCycles; else ++shortPaths;
      assert(C.every(A=>binomSets(A,2).every(([u,v])=>edge(g,u,v))));
      assert(actualDefect(pairs,C)>=3);
    }
  }
}
const stableFixture={n:8,F:[[0,1],[1,2],[2,3],[3,4],[4,5]],pairs:[[1,2],[3,4]]};
let capCases=0;
for(const w of [0,5,6,7]){
  const old=stableFixture.pairs;
  assert(old.every(C=>!C.includes(w)));
  const G=stableFixture.F;
  const fresh=Array.from({length:stableFixture.n},(_,i)=>[i]).concat(G);
  for(const C of fresh.filter(C=>C.includes(w))){
    for(const D of [[]].concat(fresh)){
      if(D.some(v=>C.includes(v))) continue;
      assert(actualDefect(old,[C,...(D.length?[D]:[])])<=2);
      ++capCases;
    }
  }
}
console.log({minCoverFixtures,touchedFixtures,threeCycles,shortPaths,p6StableCases:capCases});

function partitionsTo(n,k){
  const R=[];
  function rec(seq,m){
    if(seq.length===n){
      if(m+1===k) R.push(seq);
      return;
    }
    if(m+1+(n-seq.length)<k) return;
    for(let j=0;j<=Math.min(m+1,k-1);j++) rec(seq.concat(j),Math.max(m,j));
  }
  rec([0],0);return R;
}
function buildPattern(P){
  const C=Array(Math.max(...P)+1).fill(0);
  P.forEach((v,i)=>C[v]|=1<<i);
  const arr=new Int32Array(1<<P.length);
  const legal=Array.from({length:P.length},()=>[]);
  for(let i=0;i<C.length;i++){
    for(let m=C[i];m;m=(m-1)&C[i]){
      arr[m]=1<<i;
      legal[bitIdx(m&-m)].push(m);
    }
  }
  return {arr,legal};
}
function bitIdx(x){return 31-Math.clz32(x);}
function pairPastes(P,Q,n,capP,capQ){
  const l=P.arr,r=Q.arr;
  const legal=P.legal.map((L,i)=>[...new Set(L.concat(Q.legal[i]))]
    .sort((a,b)=>pc(b)-pc(a)));
  function rec(todo,N,a,b){
    if(N-pc(a)>capP||N-pc(b)>capQ) return false;
    if(!todo) return true;
    const z=bitIdx(todo&-todo);
    return legal[z].some(v=>(todo&v)===v && rec(todo^v,N+1,a|l[v],b|r[v]));
  }
  return rec((1<<n)-1,0,0,0);
}
const pp=partitionsTo(8,6).map(buildPattern),qq=partitionsTo(8,5).map(buildPattern);
let paste8=0;
for(const P of pp) for(const Q of qq){assert(pairPastes(P,Q,8,1,2));++paste8;}
console.log({oppositeSix:pp.length,otherFive:qq.length,asymmetricLiteralPastes:paste8});

function maxMatchingPToQ(P,Q){
  const a=Math.max(...P)+1,b=Math.max(...Q)+1;
  const N=Array.from({length:b},()=>new Set());
  for(let i=0;i<P.length;i++)N[Q[i]].add(P[i]);
  const prev=Array(a).fill(-1);
  function aug(i,s){
    for(const j of N[i]){
      if(s.has(j))continue;
      s.add(j);
      if(prev[j]===-1 || aug(prev[j],s)){prev[j]=i;return true;}
    }
    return false;
  }
  let n=0;
  for(let i=0;i<b;i++) if(aug(i,new Set()))n++;
  return n;
}
let livePatterns=0,rejectedHighDefect=0;
for(const n of [6,7,8,9,10]){
  const canonical=[[0,0,0,...Array.from({length:n-3},(_,i)=>i+1)],
    [0,0,1,1,...Array.from({length:n-4},(_,i)=>i+2)]];
  const qps=partitionsTo(n,n-3);
  const models=qps.map(buildPattern);
  let ok=0, bad=0;
  for(const P of canonical){
    const p=buildPattern(P);
    for(let i=0;i<qps.length;i++){
      if(n-maxMatchingPToQ(P,qps[i])>3){bad++;continue;}
      assert(pairPastes(p,models[i],n,1,2));
      ok++;
    }
  }
  livePatterns+=ok;rejectedHighDefect+=bad;
  console.log({n,compatibleDefectThreePastes:ok,excludedDefectTooHigh:bad});
}
console.log({normalizedDefectThreePastes:livePatterns,rejectedHighDefect});
