"use strict";

function *comb(xs,k,start=0,prefix=[]){
  if(k===0){yield prefix;return;}
  for(let i=start;i<=xs.length-k;i++)yield* comb(xs,k-1,i+1,prefix.concat(xs[i]));
}
function *perm(A,i=0){
  if(i===A.length){yield [...A];return;}
  for(let j=i;j<A.length;j++){[A[i],A[j]]=[A[j],A[i]];yield* perm(A,i+1);[A[i],A[j]]=[A[j],A[i]];}
}
function shapes(n){
 const V=Array.from({length:n},(_,i)=>i), T=[...comb(V,3)], E=[...comb(V,2)];
 const set=A=>A.reduce((m,i)=>m|(1<<i),0), TK=new Map(T.map((t,k)=>[set(t),k])), EK=new Map(E.map((e,k)=>[set(e),k]));
 const TE=T.map(t=>[...comb(t,2)].map(e=>EK.get(set(e))).reduce((m,k)=>m|(1<<k),0));
 const TB=T.map(set);
 const PS=[...perm(V)].map(P=>[
   T.map(t=>TK.get(set(t.map(x=>P[x])))),
   E.map(e=>EK.get(set(e.map(x=>P[x]))))
 ]);
 const deg=Int8Array.from(V,()=>3), D=[], F=[], done=new Set(), reps=[], stats={};
 const usedRank=Array(n).fill(0);
 function bake(){
   const key=D.join(",")+";"+F.reduce((s,i)=>s|(1<<i),0);
   stats[D.length]=(stats[D.length]||0)+1;
   if(done.has(key))return;
   reps.push({n,T:D.map(i=>T[i]),E:F.map(i=>E[i])});
   for(const [P,Q] of PS){
     const t=D.map(i=>P[i]).sort((a,b)=>a-b);
     const e=F.reduce((s,i)=>s|(1<<Q[i]),0);
     done.add(t.join(",")+";"+e);
   }
 }
 function pairs(used,i=0){
  if(i===n){bake();return;}
  if(deg[i]===0){pairs(used,i+1);return;}
  const good=V.slice(i+1).filter(j=>deg[j]>0&&!(used>>EK.get((1<<i)|(1<<j))&1));
  const k=deg[i];
  for(const A of comb(good,k)){
    deg[i]=0;
    for(const j of A){deg[j]--;F.push(EK.get((1<<i)|(1<<j)));}
    pairs(used,i+1);
    for(const j of A){deg[j]++;F.pop();}
    deg[i]=k;
  }
 }
 function tri(wanted,used=0,j=0){
  if(wanted===0){pairs(used);return;}
  for(let k=j;k<=T.length-wanted;k++){
    if((TE[k]&used)||T[k].some(i=>deg[i]===0||3+3-deg[i]+1>=n))continue;
    let b=TB[k], br=-1;
    for(let i=0;i<n&&b;i++)if(b>>i&1){if(!usedRank[i]){br=i;break;}b^=usedRank[i];}
    if(br<0)continue;
    usedRank[br]=b;
    for(const i of T[k])deg[i]--;
    D.push(k); tri(wanted-1,used|TE[k],k+1); D.pop();
    for(const i of T[k])deg[i]++;
    usedRank[br]=0;
  }
 }
 for(let t=(n%2)||2;t<=Math.min(n,Math.floor(n*(n-1)/6));t+=2)tri(t);
 return {stats, reps, represented:done.size};
}

const mul=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]];
const inv=[0,1,3,2];
function solver(G){
  const {n,T,E}=G, row=[], A=[];
  for(let v=0;v<n;v++){
    const N=new Set(), t=T.filter(h=>h.includes(v)).length;
    for(const e of [...T,...E])if(e.includes(v))for(const w of e)if(w!==v)N.add(w);
    const f=Array.from({length:n},(_,i)=>N.has(i)?1:0);
    row.push([f.map((c,i)=>i===v?(t%2?0:2):c), f.map((c,i)=>i===v?(t%2?1:3):c)]);
  }
  for(const [a,b,c] of T){
    A.push([Array.from({length:n},(_,i)=>i===a?1:i===b?2:i===c?3:0),
            Array.from({length:n},(_,i)=>i===a?1:i===b?3:i===c?2:0)]);
  }
  const B=[...A,...row], good=[];
  let leaves=0, possible=0;
  function dfs(k, basis, mask){
    if(k===B.length){
      leaves++;
      const rank=basis.filter(x=>x).length;
      const free=Array.from({length:n},(_,i)=>i).filter(i=>!basis[i]);
      const y=Array.from({length:n},()=>Array(free.length).fill(0));
      for(let i=n-1;i>=0;i--){
        if(!basis[i]){y[i][free.indexOf(i)]=1;continue;}
        const R=basis[i];
        for(let j=i+1;j<n;j++) if(R[j])for(let s=0;s<free.length;s++)y[i][s]^=mul[R[j]][y[j][s]];
      }
      if(y.some(v=>!v.some(c=>c)))return;
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let z=1;z<=3;z++)
        if(y[i].every((v,s)=>v===mul[z][y[j][s]]))return;
      possible++;
      good.push({dim:n-rank,mask,y});
      return;
    }
    for(let b=0;b<2;b++){
      let r=B[k][b].slice(), j;
      for(j=0;j<n;j++) if(r[j]){
        const t=r[j];
        if(!basis[j]){
          const sc=inv[t];
          r=r.map(v=>mul[sc][v]);
          break;
        }
        for(let s=j;s<n;s++)r[s]^=mul[t][basis[j][s]];
      }
      if(j<n)basis[j]=r;
      dfs(k+1,basis,mask|(b<<k));
      if(j<n)basis[j]=undefined;
    }
  }
  dfs(0,Array(n),0);
  return {leaves,possible,good};
}

function verifyIndependent(n, canonical) {
  if(n!==7)throw new Error("independent enumeration specialized to 7");
  const V=Array.from({length:n},(_,i)=>i), T=[...comb(V,3)], E=[...comb(V,2)];
  const set=A=>A.reduce((m,i)=>m|(1<<i),0);
  const Tk=new Map(T.map((a,i)=>[set(a),i])), Ek=new Map(E.map((a,i)=>[set(a),i]));
  const ps=[...perm(V)];
  const tToE=T.map(A=>
    (1<<Ek.get(set([A[0],A[1]])))|(1<<Ek.get(set([A[0],A[2]])))|(1<<Ek.get(set([A[1],A[2]]))));
  const tToV=T.map(set);
  const labels=new Map(), byRep=Array(canonical.length).fill(0);
  // Expand the representative orbits explicitly; reject any mixed orbit.
  for(const [i,G] of canonical.entries())for(const p of ps){
    const ts=G.T.map(A=>Tk.get(set(A.map(v=>p[v])))).sort((a,b)=>a-b);
    const em=G.E.reduce((m,A)=>m|(1<<Ek.get(set(A.map(v=>p[v])))),0);
    const key=ts.join(",")+";"+em;
    if(labels.has(key)&&labels.get(key)!==i)throw new Error("two representatives equivalent");
    labels.set(key,i);
  }
  const bins=new Map(), stats={};
  function degreeKey(D){return D.reduce((m,r,i)=>m|(r<<(2*i)),0);}
  const idxE=Array.from({length:E.length},(_,i)=>i),idxT=Array.from({length:T.length},(_,i)=>i);
  // Independent route: first construct every simple pair graph with the
  // right possible numbers of edges, classifying only by its degree vector.
  for(const k of [3,6,9])for(const EE of comb(idxE,k)){
    const D=Array(n).fill(0);let mask=0;
    for(const e of EE){
      mask|=1<<e;
      const [a,b]=E[e];D[a]++;D[b]++;
    }
    if(D.some(d=>d>3))continue;
    const key=degreeKey(D);
    if(!bins.has(key))bins.set(key,[]);
    bins.get(key).push(mask);
  }
  // t=7 is impossible: all 21 support pairs lie in the 7 triples,
  // and the GF(2) Gram matrix of these triples is all-ones, not invertible.
  for(const t of [1,3,5])for(const TT of comb(idxT,t)){
    let em=0,bad=false;
    const D=Array(n).fill(3);
    for(const u of TT){
      const m=tToE[u];
      if(m&em){bad=true;break;}
      em|=m;
      T[u].forEach(v=>D[v]--);
    }
    if(bad||D.some(d=>d<0))continue;
    // Independent rank check by trying all nonempty subset sums in GF(2).
    for(let m=1;m<(1<<t);m++){
      let x=0;
      for(let j=0;j<t;j++)if(m>>j&1)x^=tToV[TT[j]];
      if(!x){bad=true;break;}
    }
    if(bad)continue;
    for(const m of bins.get(degreeKey(D))||[]){
      if(em&m)continue;
      const key=TT.join(",")+";"+m;
      if(!labels.has(key))throw new Error("missing incidence "+key);
      const i=labels.get(key);labels.delete(key);byRep[i]++;
      stats[t]=(stats[t]||0)+1;
    }
  }
  if(labels.size)throw new Error("inadmissible or unvisited orbit labels "+labels.size);
  return {stats,byRep,pairDegreeBins:bins.size};
}
function verifyLinearIndependent(G, first) {
  const {n,T,E}=G, mask=(1<<n)-1;
  function form(A){return A.reduce((m,[i,c])=>m^((c&1)<<i)^((c>>1)<<(n+i)),0);}
  function w(x){const a=x&mask,b=x>>n;return b|((a^b)<<n);}
  function wm(x,k){return k===0?0:k===1?x:k===2?w(x):w(w(x));}
  function original(v){
    const neighbors=[...T,...E].filter(A=>A.includes(v)).flat().filter(a=>a!==v);
    const t=T.reduce((k,A)=>k+(A.includes(v)?1:0),0);
    const N=form(neighbors.map(i=>[i,1]));
    return [N^form([[v,t%2?0:2]]), N^form([[v,t%2?1:3]])];
  }
  const rows=[...T.map(([a,b,c])=>[form([[a,1],[b,2],[c,3]]),form([[a,1],[b,3],[c,2]])]),
              ...Array.from({length:n},(_,v)=>original(v))];
  const impossible=[];
  for(let i=0;i<n;i++)impossible.push(form([[i,1]]));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let r=1;r<4;r++)impossible.push(form([[i,1],[j,r]]));
  const alt=[];
  for(let m=0;m<(1<<rows.length);m++){
    const b=new Int32Array(2*n);
    let r=0;
    function insert(x) {
      for(let j=2*n-1;j>=0;j--) if((x>>j)&1){
        if(!b[j]){b[j]=x;r++;return;}
        x^=b[j];
      }
    }
    function inRowSpan(x) {
      for(let j=2*n-1;j>=0;j--)if(x>>j&1)x^=b[j];
      return x===0;
    }
    // GF(4)-span is the GF(2)-span of each row and its omega multiple.
    for(let i=0;i<rows.length;i++){
      const x=rows[i][(m>>i)&1];insert(x);insert(w(x));
    }
    if(r%2)throw new Error("odd GF(2) rank for GF(4) subspace");
    if(impossible.some(inRowSpan))continue;
    alt.push({mask:m,dim:n-r/2});
    const U=[1,4,6], Z=[2,3,5];
    if(!inRowSpan(form([[0,1],...U.map(v=>[v,1])])))throw new Error("t sum");
    const good=[];
    for(const o of [2,3]){
      const o2=o^1;
      if(U.every((x,i)=>inRowSpan(form([[Z[i],1],[x,o],[0,o2]]))))good.push(o);
    }
    if(good.length!==1)throw new Error("not exactly one normalization orientation");
    alt.at(-1).omega=good[0];
    // Independently check the representative parametric matrix spans the
    // permitted solution space rather than just matching the reported rank.
    const f=first.good.find(y=>y.mask===m);
    if(!f||f.dim!==n-r/2)throw new Error("missing parametric solution "+m);
    for(let i=0;i<rows.length;i++)for(let k=0;k<f.dim;k++){
      const z=rows[i][(m>>i)&1];
      let s=0;
      for(let j=0;j<n;j++){
        const c=((z>>j)&1)|(((z>>(j+n))&1)<<1);
        const y=f.y[j][k];
        s^=c===0?0:c===1?y:c===2?((y>>1)|(((y&1)^(y>>1))<<1)):(y===0?0:y===1?3:y===2?1:2);
      }
      if(s)throw new Error("wrong parametric solution");
    }
  }
  if(alt.length!==first.good.length)throw new Error("linear branches differ");
  return alt;
}
function auditVieta() {
  let cases=0;
  // Symbolic ring F4[t,sigma,tau], with a sparse base-16 exponent packing.
  const add=(...ps)=>{
    const z=new Map();
    for(const p of ps)for(const [m,c] of p){
      z.set(m,(z.get(m)||0)^c);if(!z.get(m))z.delete(m);
    }
    return z;
  };
  const prod=(p,q)=>add(...[...p].flatMap(([a,x])=>[...q].map(([b,y])=>new Map([[a+b,mul[x][y]]]))));
  const sq=p=>prod(p,p);
  const c=x=>new Map(x?[[0,x]]:[]);
  const v=e=>new Map([[e,1]]);
  const [t,s,r]=[v(1),v(16),v(256)];
  for(const o of [2,3]){
    const u=mul[o][o],one=c(1);
    const V=prod(c(o),add(one,t));
    const W=add(prod(c(u),sq(t)),prod(c(o),t),prod(c(u),add(s,one)));
    const C=add(sq(sq(t)),prod(prod(sq(t),t),V),prod(sq(t),W),prod(prod(t,W),V),sq(W),sq(sq(V)));
    const Q=add(prod(sq(t),t),sq(t),prod(s,t),r);
    const Rem=add(prod(add(one,prod(c(u),s)),sq(t)),prod(add(r,prod(c(o),s),one),t),prod(c(u),r),prod(c(o),sq(s)));
    if(add(C,prod(add(t,c(u)),Q),Rem).size)throw new Error("Vieta remainder mismatch");
    const replace=(P,sv,rv)=>add(...[...P].map(([e,b])=>{
      const ss=e>>4&15, rr=e>>8&15, tt=e&15;
      for(let j=0;j<ss;j++)b=mul[b][sv];
      for(let j=0;j<rr;j++)b=mul[b][rv];
      return b?new Map([[tt,b]]):new Map();
    }));
    if(replace(Rem,o,o).size)throw new Error("Vieta terminal remainder");
    cases+=2;
  }
  return cases;
}


const started=Date.now(), total=shapes(7);
const independent=verifyIndependent(7,total.reps);
if(JSON.stringify(total.stats)!==JSON.stringify(independent.stats))throw new Error("incidence count mismatch");
const table=total.reps.map((G,i)=>{
  const v=solver(G), independentLinear=verifyLinearIndependent(G,v);
  return {i,triples:G.T.map(x=>x.join("")),pairs:G.E.map(x=>x.join("")),
          orbit:independent.byRep[i],branches:v.leaves,linearSurvivors:independentLinear,
          freeCoordinateMatrices:v.good};
});
const output={incidenceByTripleCount:total.stats,represented:total.represented,
              pairDegreeBins:independent.pairDegreeBins,classes:table.length,
              testedBranches:table.reduce((s,x)=>s+x.branches,0),
              symbolicVietaChecks:auditVieta(),table,milliseconds:Date.now()-started};
globalThis.auditLine=JSON.stringify(output,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
