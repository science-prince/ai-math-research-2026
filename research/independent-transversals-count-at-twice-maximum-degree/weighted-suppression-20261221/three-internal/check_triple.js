'use strict';

/*
Independent integer regression for the local row/column statement.
Each weight is represented by an integer in [0,Q] and each part has 2d
vertices. A path with m arms has conditional denominator d^(m-1)*Q^m.
All intermediates are exact JS safe integers in these bounded tests;
there is no floating point comparison of mathematical quantities.
No random check is a proof. The analytic proof is in PROGRESS.md.
*/
const assert = require('node:assert/strict');
const N = (d) => 2*d;
const zero = (n) => Array.from({length:n},()=>Array(n).fill(0));
const sums = (v) => v.reduce((a,b)=>a+b,0);
const mass = (M) => sums(M.map(sums));
const trans = (M) => M[0].map((_,i)=>M.map(r=>r[i]));
const reverse = (A) => A.slice().reverse().map(trans);
const copy = (A) => A.map(M=>M.map(r=>r.slice()));
function safe(n) { assert(Number.isSafeInteger(n)); return n; }

function validate(A,d,Q) {
  const n=N(d);
  const deg=Array.from({length:A.length+1},()=>Array(n).fill(0));
  for(let arm=0;arm<A.length;arm++){
    const M=A[arm]; assert.equal(M.length,n);
    for(let i=0;i<n;i++){
      assert.equal(M[i].length,n);
      for(let j=0;j<n;j++){
        const w=safe(M[i][j]); assert(w>=0 && w<=Q);
        deg[arm][i]+=w; deg[arm+1][j]+=w;
      }
    }
  }
  for(const D of deg) for(const v of D) assert(v<=d*Q);
  return deg;
}

function denominator(A,d,Q) {
  return safe(d**(A.length-1)*Q**A.length);
}
function matrixRow(A,d,Q,x) {
  let r=A[0][x].map(w=>Q-w);
  for(const M of A.slice(1)) {
    const r0=r;
    r=r0.map((_,j)=>safe(sums(r0.map((p,i)=>safe(p*(Q-M[i][j]))))));
  }
  return r;
}
function brutePair(A,d,Q,x,y) {
  const rec = (arm,last) => {
    if(arm===A.length-1) return Q-A[arm][last][y];
    let v=0;
    for(let j=0;j<N(d);j++) v+= (Q-A[arm][last][j])*rec(arm+1,j);
    return safe(v);
  }
  return rec(0,x);
}
function row(A,d,Q,x) {
  const den=denominator(A,d,Q);
  const ways=matrixRow(A,d,Q,x);
  return {ways,den,dm:safe(sums(ways.map(z=>Math.max(den-z,0))))};
}
function total(A,d,Q) {
  return safe(sums(A[0].map((_,x)=>row(A,d,Q,x).dm)));
}

let seed=0xffe32321;
function rng() {
  seed ^= (seed<<13); seed ^= (seed>>>17); seed ^= (seed<<5);
  return seed>>>0;
}
function rnd(n){ assert(n>0); return rng()%n; }
function shuffle(a) {
  for(let i=a.length-1;i>=1;i--) {const j=rnd(i+1); [a[i],a[j]]=[a[j],a[i]];}
  return a;
}

const stats={paths:0,rows:0,brutePairs:0,positiveRows:0,positiveTightRows:0,quantitativeStrictRows:0,
             extreme:{alpha0:0,alpha1:0,E0:0,E1:0},
             byBranch:{light_high:0,light_low:0,heavy:0},
             posByBranch:{light_high:0,light_low:0,heavy:0},
             sampleFamilies:{}};
function testTriple(A,d,Q,kind,brute=false) {
  assert.equal(A.length,4); validate(A,d,Q);
  stats.paths++;
  stats.sampleFamilies[kind]=(stats.sampleFamilies[kind]||0)+1;
  for(const orient of [A,reverse(A)]) {
    // All exact comparisons use the common scale d^2 Q for the light/heavy arm.
    const E=mass(orient[2]);
    for(let x=0;x<N(d);x++){
      const {ways,den,dm}=row(orient,d,Q,x);
      const ar=sums(orient[0][x]);
      const branch=E>d*d*Q?'heavy': ar*d>=E?'light_high':'light_low';
      stats.rows++; stats.byBranch[branch]++;
      if(ar===0) stats.extreme.alpha0++;
      if(ar===d*Q) stats.extreme.alpha1++;
      if(E===0) stats.extreme.E0++;
      if(E===d*d*Q) stats.extreme.E1++;
      if(dm>0){ stats.positiveRows++; stats.posByBranch[branch]++; }
      const lhs=safe(dm*Q), rhs=safe(ar*den);
      assert(lhs<=rhs,JSON.stringify({d,Q,x,lhs,rhs,kind,E,branch,orient}));
      if(dm>0 && lhs===rhs) stats.positiveTightRows++;
      // Independently verify the quantitative slack multiplier as well.
      // BigInt is used here because the extra cube can exceed the safe Number range.
      const m=BigInt(d*d*Q), em=BigInt(E);
      const [gnum,gden] = em<=m ? [m**3n-(m-em)**3n,m**3n] : [2n*m-em,m];
      assert(BigInt(lhs)*gden<=BigInt(rhs)*gnum);
      if(dm>0 && E!==d*d*Q){
        assert(lhs<rhs);
        stats.quantitativeStrictRows++;
      }
      if(brute) for(let y=0;y<N(d);y++){
        assert.equal(ways[y],brutePair(orient,d,Q,x,y)); stats.brutePairs++;
      }
    }
  }
}

// Every matching of the four consecutive K_{2,2} interfaces.
function allD1(){
  const d=1,Q=1,n=N(d), A=Array.from({length:4},()=>zero(n));
  const deg=Array.from({length:5},()=>Array(n).fill(0));
  const edges=Array.from({length:16},(_,i)=>[i>>2,(i>>1)&1,i&1]);
  function go(i){
    if(i===edges.length){testTriple(A,d,Q,'all_width2_integral',true);return;}
    const [a,x,y]=edges[i]; go(i+1);
    if(!deg[a][x]&&!deg[a+1][y]){
      deg[a][x]++; deg[a+1][y]++; A[a][x][y]=1; go(i+1);
      deg[a][x]--; deg[a+1][y]--; A[a][x][y]=0;
    }
  }
  go(0);
}
allD1();

// Tight one-way K_{d,d} arms; no path extends a 0-to-1 endpoint choice.
for(let d=1;d<=9;d++){
  const n=N(d), Q=1, A=Array.from({length:4},()=>zero(n));
  for(const M of A)for(let i=0;i<d;i++)for(let j=d;j<n;j++)M[i][j]=1;
  testTriple(A,d,Q,'tight_mode_paths',d<=3);
  assert.equal(total(A,d,Q),d*d*denominator(A,d,Q));
}

// All previous exact negative witnesses remain negative in their actual domains.
{
  const d=2,Q=1,n=N(d), A=[zero(n),zero(n)];
  A[0][0][3]=1;
  for(let i=0;i<3;i++)for(const j of [i,(i+1)%3])A[1][i][j]=1;
  validate(A,d,Q);
  // A singleton is not automatically suppressible: actual row mass 3/4 vs 1/2.
  const {den,dm}=row(A,d,Q,0);
  assert.equal(4*dm,3*d*den);
  assert.equal(sums(A[0][0]),1);
  assert(dm*Q>sums(A[0][0])*den);
}
function binaryWitness(){
  const d=4,Q=1,n=N(d),A=[zero(n),zero(n),zero(n)];
  const c=[0,1], g=[2,3,4,5], tail=[2,3,4,5,6,7];
  for(let i=0;i<4;i++)for(const j of g)A[0][i][j]=1;
  for(const i of [4,5])for(const j of c)A[0][i][j]=1;
  for(const i of c)for(const j of c)A[1][i][j]=1;
  for(let y=0;y<6;y++)for(let t=0;t<4;t++)A[2][tail[(y+t)%6]][y]=1;
  return A;
}
{
  const d=4,Q=1,A=binaryWitness(); validate(A,d,Q);
  assert.equal(8*total(A,d,Q),3*d*d*denominator(A,d,Q));
  const B=copy(A); B[0]=zero(N(d));
  const rows=[[2,3,4,5],[2,3,4,5],[0,1,2,3],[0,2,4,5],[1,3,4,5]];
  rows.forEach((r,i)=>r.forEach(j=>B[0][i][j]=1));
  validate(B,d,Q);
  assert.deepEqual(sumsByColumn(B[0]),sumsByColumn(A[0]));
  assert.equal(32*total(B,d,Q),9*d*d*denominator(B,d,Q));
}
function sumsByColumn(M){return trans(M).map(sums);}
function alternatingWitness(t) {
  const A=[[[2,0,0,0],[0,1,2,1],[0,0,0,2],[0,1,1,0]],
           [[0,2,0,0],[2,0,0,0],[0,0,1,0],[0,0,0,1]],
           [[1,1,0,0],[0,0,0,2],[0,1,2,0],[1,2,0,0]]];
  const edge=[[0,1,3,1],[0,1,1,-1],[0,3,1,1],[0,3,2,-1],[1,2,2,1],
              [2,2,1,-1],[2,0,1,1],[2,0,0,-1],[2,3,0,1],[1,3,3,-1]];
  for(const [a,i,j,s] of edge)A[a][i][j]+=s*t;
  return A;
}
for(const t of [-1,0,1]){
  const d=2,Q=2,A=alternatingWitness(t); validate(A,d,Q);
  assert.equal(total(A,d,Q),t===0?10:8);
  assert.equal(d*d*denominator(A,d,Q),128);
}

function addRandom(A,d,Q,arms,rounds=2){
  const n=N(d),deg=validate(A,d,Q), cap=d*Q;
  let edges=[];
  for(const a of arms)for(let i=0;i<n;i++)for(let j=0;j<n;j++)edges.push([a,i,j]);
  for(let t=0;t<rounds;t++) {
    for(const [a,i,j] of shuffle(edges)) {
      const top=Math.min(cap-deg[a][i],cap-deg[a+1][j],Q-A[a][i][j]);
      if(top>0 && rnd(4)!==0) {
        const w=rnd(3)===0?top:1+rnd(top);
        A[a][i][j]+=w; deg[a][i]+=w; deg[a+1][j]+=w;
      }
    }
  }
  return A;
}
function extend(A,d,Q,left) {
  if(left) A=reverse(A);
  const B=copy(A); B.push(zero(N(d)));
  return addRandom(B,d,Q,[3],1+rnd(2));
}
// Embed each binary/alternating-rounding obstruction as a real contiguous
// three-arm subpath of multiple feasible four-arm weighted paths.
for(let i=0;i<160;i++){
  let left=i%2===0;
  testTriple(extend(binaryWitness(),4,1,left),4,1,'binary_witness_extensions',i<2);
  for(const t of [-1,0,1])
    testTriple(extend(alternatingWitness(t),2,2,left),2,2,'alternating_witness_extensions',i<2);
}

for(let it=0;it<2800;it++){
  const d=1+rnd(8), Q=[1,2,3,4,7][rnd(5)], n=N(d);
  const A=Array.from({length:4},()=>zero(n));
  const s=it%7, armList=[0,1,2,3];
  if(s<4) addRandom(A,d,Q,[s],1+rnd(2)); // one pre-densified arm
  if(s===4) addRandom(A,d,Q,[0,2],1+rnd(2));
  if(s===5) addRandom(A,d,Q,[1,3],1+rnd(2));
  addRandom(A,d,Q,armList,1+rnd(2));
  testTriple(A,d,Q,'seeded_integer_numerator_paths',it<20&&d<=3);
}

// Global cap is saturated consistently in options at template width3/4/5/6.
// Each lambda palette is exact: normalized blow-up permits edge numerators Q-1 and Q.
for(let it=0;it<180;it++){
  const d=2+rnd(6), Q=2+rnd(6), n=N(d);
  const A=Array.from({length:4},()=>zero(n));
  const ord=shuffle([0,1,2,3,4].map(()=>shuffle([...Array(n).keys()])));
  const gap=1+rnd(Q-1);
  // Interfere with both extremal modes, perturb degrees, then add arbitrary edges.
  for(let a=0;a<4;a++)for(let j=0;j<d;j++)for(let k=d;k<n;k++)
    A[a][ord[a][j]][ord[a+1][k]]=Q-(rnd(5)===0?gap:0);
  addRandom(A,d,Q,[0,1,2,3],1);
  testTriple(A,d,Q,'perturbed_tight_paths',it<2);
}
console.log(JSON.stringify(stats,null,2));
