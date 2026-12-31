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

function canonicalShapes(n){
 const V=Array.from({length:n},(_,i)=>i), T=[...comb(V,3)], E=[...comb(V,2)];
 const set=A=>A.reduce((m,i)=>m|(1<<i),0), TK=new Map(T.map((t,k)=>[set(t),k])), EK=new Map(E.map((e,k)=>[set(e),k]));
 const TE=T.map(t=>[...comb(t,2)].map(e=>EK.get(set(e))).reduce((m,k)=>m|(1<<k),0));
 const TB=T.map(set), degKey=D=>D.reduce((m,d,i)=>m|(d<<(2*i)),0), fact=V.map((_,i)=>i+1).reduce((a,b)=>a*b,1);
 const Pcache=new Map();
 function permsCanonical(D){
   const key=degKey(D);
   if(Pcache.has(key))return Pcache.get(key);
   const groups=[0,1,2,3].map(r=>V.filter(i=>D[i]===r));
   const P=[], p=Array(n);
   function rec(g,j){
     if(g===4){P.push([...p]);return;}
     for(const L of perm(groups[g])){L.forEach((i,k)=>p[i]=j+k);rec(g+1,j+L.length);}
   }
   rec(0,0);Pcache.set(key,P);return P;
 }
 function minT(A,D){
   let min=null, K=null;
   for(const pi of permsCanonical(D)){
     const a=A.map(t=>TK.get(set(T[t].map(v=>pi[v])))).sort((a,b)=>a-b);
     const k=a.map(t=>String.fromCharCode(32+t)).join("");
     if(min===null||k<min){min=k;K=a;}
   }
   return [min,K];
 }
 function ranks(A){
   const piv=new Int16Array(n);
   for(const k of A){
     let row=TB[k], found=false;
     for(let i=0;i<n;i++)if(row>>i&1){if(!piv[i]){piv[i]=row;found=true;break;}row^=piv[i];}
     if(!found)return false;
   }
   return true;
 }
 function data(A){
   const D=new Int8Array(n);
   let used=0;
   for(const k of A){used|=TE[k];for(const v of T[k])D[v]++;}
   return {D,used};
 }
 function up(last){
   const seen=new Map();
   for(const A of last){
     const {D,used}=data(A);
     for(let k=0;k<T.length;k++){
       if((TE[k]&used)||T[k].some(i=>D[i]>=3||D[i]>=n-4))continue;
       const AA=A.concat(k);
       if(!ranks(AA))continue;
       T[k].forEach(v=>D[v]++);
       const [key,newA]=minT(AA,D);
       T[k].forEach(v=>D[v]--);
       if(!seen.has(key))seen.set(key,newA);
     }
   }
   return [...seen.values()];
 }
 function paired(A){
   const {D,used}=data(A), ds=Array.from(D,x=>3-x);
   const ts=A.join(",");
   const stable=permsCanonical(D).filter(p=>A.map(a=>TK.get(set(T[a].map(v=>p[v])))).sort((a,b)=>a-b).join(",")===ts).map(p=>E.map(e=>1<<EK.get(set(e.map(v=>p[v])))));
   if(!stable.length)throw Error("no identity");
   const pt=A.map(i=>T[i]), ps=[], usedEs=[];
   let test=0; const seen=new Set();
   function add(){
     test++;
     const m=usedEs.reduce((x,k)=>x|(1<<k),0);
     if(seen.has(m))return;
     let aut=0;
     for(const pi of stable){
       const w=usedEs.reduce((x,k)=>x|pi[k],0);
       seen.add(w);
       if(w===m)aut++;
     }
     if(fact%aut)throw Error("noninteger orbit");
     ps.push({n,T:pt,E:usedEs.map(i=>E[i]),orbit:fact/aut});
   }
   function pair(i=0){
     if(i===n){add();return;}
     if(ds[i]===0){pair(i+1);return;}
     const good=V.slice(i+1).filter(j=>ds[j]>0&&!(used>>EK.get((1<<i)|(1<<j))&1));
     const k=ds[i];
     for(const A of comb(good,k)){
       ds[i]=0;
       for(const j of A){ds[j]--;usedEs.push(EK.get((1<<i)|(1<<j)));}
       pair(i+1);
       for(const j of A){ds[j]++;usedEs.pop();}
       ds[i]=k;
     }
   }
   pair();
   if(seen.size!==test)throw Error("stabilizer orbit mismatch "+seen.size+" "+test);
   return ps;
 }
 const levels=[], reps=[], tripleReps=[]; let prev=[[]];
 for(let t=1;t<=n;t++){
   prev=up(prev);
   const here=(t%2===n%2)?prev.flatMap(a=>paired(a)):[];
   levels.push([t,prev.length,here.length,here.reduce((s,g)=>s+g.orbit,0)]); reps.push(...here);
   if(t%2===n%2)tripleReps.push([t,prev.map(A=>A.map(i=>T[i]))]);
 }
 return {levels,reps,tripleReps};
}

function independentEight(data){
 const n=8,V=Array.from({length:n},(_,i)=>i), T=[...comb(V,3)], E=[...comb(V,2)];
 const S=A=>A.reduce((m,i)=>m|(1<<i),0);
 const Tk=new Map(T.map((a,i)=>[S(a),i])), Ek=new Map(E.map((a,i)=>[S(a),i]));
 const tm=T.map(S), te=T.map(A=>[...comb(A,2)].reduce((m,e)=>m|(1<<Ek.get(S(e))),0));
 const ps=[...perm(V)];
 const tl=new Map(), allParts=new Map(), pairs=new Map(), labeled=new Map();
 const tKey=A=>A.map(t=>Tk.get(S(t))).sort((a,b)=>a-b).join(",");
 const pKey=A=>A.reduce((m,e)=>m|(1<<Ek.get(S(e))),0);
 for(const [k,Ts] of data.tripleReps)for(const A of Ts){
   if(tl.has(tKey(A)))throw new Error("repeated representative triples");
   tl.set(tKey(A),A); pairs.set(tKey(A),[]); 
 }
 for(const [i,G] of data.reps.entries()){
   const target=pairs.get(tKey(G.T));
   if(!target)throw new Error("bad pair pattern");
   target.push([i,G]);
 }
 const permT=A=>A.map(t=>Tk.get(S(t))).sort((a,b)=>a-b);
 const actualFixed={};
 for(const [key,A] of tl){
   const seen=new Set(), stabilizer=[];
   for(const pi of ps){
     const b=permT(A.map(e=>e.map(v=>pi[v]))), K=b.join(",");
     if(b[0]===0){
       if(allParts.has(K)&&allParts.get(K)!==key)throw new Error("same triple orbit");
       allParts.set(K,key);seen.add(K);
     }
     if(K===key)stabilizer.push(pi);
   }
   if(!seen.size||!stabilizer.length)throw new Error("orbit missing initial triple/identity");
   const y=labeled.get(A.length)||[];
   y.push({part:key,spanRank:A.length,stabilizer:stabilizer.length,fixedFirst:seen.size});
   labeled.set(A.length,y);
   const orbit=new Map();
   for(const [i,G] of pairs.get(key))for(const pi of stabilizer){
     const m=pKey(G.E.map(e=>e.map(v=>pi[v])));
     if(orbit.has(m)&&orbit.get(m)!==i)throw new Error("same pair orbit");
     orbit.set(m,i);
   }
   const orbitExpected=Array(data.reps.length).fill(0);
   for(const i of orbit.values())orbitExpected[i]++;
   for(const [i,G] of pairs.get(key)){
     const aut=stabilizer.length/orbitExpected[i];
     if(ps.length/aut!==G.orbit)throw new Error("orbit weight differs");
   }
   const used=A.reduce((m,t)=>m|te[Tk.get(S(t))],0);
   const allowed=E.map((e,i)=>i).filter(i=>!(used>>i&1)), req=Array(n).fill(3);
   A.forEach(t=>t.forEach(v=>req[v]--));
   let hits=0;
   // Independent pairing oracle: exhaust all subsets of the required size,
   // check degree vectors afterwards, and compare complete stabilizer orbits.
   for(const B of comb(allowed,(3*n-3*A.length)/2)){
     const D=Array(n).fill(0);
     B.forEach(j=>{const [a,b]=E[j];D[a]++;D[b]++;});
     if(D.some((d,i)=>d!==req[i]))continue;
     const m=B.reduce((x,j)=>x|(1<<j),0);
     if(!orbit.delete(m))throw new Error("pair orbit missing actual subset "+[key,m]);
     hits++;
   }
   if(orbit.size)throw new Error("unmatched proposed pair orbits");
   y.at(-1).pairRealizationsOnRepresentative=hits;
 }
 // Independent triple enumeration after fixing some triple to 012.
 // Use explicit generation of an F2 span, not canonical augmentation or row elimination.
 const L=[0];
 function exactTriples(start,used,span,degree){
   const k=L.length;
   if((k%2)===0){
     const key=L.join(",");
     if(!allParts.delete(key))throw new Error("triple orbit missing actual subset "+key);
     actualFixed[k]=(actualFixed[k]||0)+1;
   }
   if(k===n)return;
   for(let i=start;i<T.length;i++){
     if(te[i]&used || span.includes(tm[i]) || T[i].some(v=>degree[v]===3))continue;
     const ds=degree.slice(); T[i].forEach(v=>ds[v]++);
     L.push(i);exactTriples(i+1,used|te[i],span.concat(span.map(x=>x^tm[i])),ds);L.pop();
   }
 }
 exactTriples(1,te[0],[0,tm[0]],Array.from({length:n},(_,i)=>i<3?1:0));
 if(allParts.size)throw new Error("unmatched proposed triple orbits "+allParts.size);
 return {fixedFirstTripleCounts:actualFixed,orbitEvidence:[...labeled]};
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
    if(n!==7)continue;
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


const started=Date.now(), total=canonicalShapes(8), independence=independentEight(total);
const table=total.reps.map((G,i)=>{
  const first=solver(G), second=verifyLinearIndependent(G,first);
  return {i,triples:G.T.map(x=>x.join("")),pairs:G.E.map(x=>x.join("")),
          orbit:G.orbit,testedBranches:first.leaves,surviving:first.good.length,independentSurviving:second.length};
});
if(table.some(t=>t.surviving||t.independentSurviving))throw new Error("at least one possible eight-point shape");
const output={levels:total.levels,independence,classes:table.length,
              labeled:table.reduce((s,t)=>s+t.orbit,0),testedBranches:table.reduce((s,t)=>s+t.testedBranches,0),
              table,milliseconds:Date.now()-started};
globalThis.auditLine=JSON.stringify(output,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
