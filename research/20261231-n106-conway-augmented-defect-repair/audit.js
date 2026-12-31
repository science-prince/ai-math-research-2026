// Independent integer audit of fixtures: Bareiss determinants and direct counts.
"use strict";
const assert=require("node:assert/strict"),R=n=>Array.from({length:n},(_,i)=>i),mod=(a,m)=>(a%m+m)%m;
const empty=n=>R(n).map(()=>new Uint8Array(n));
function put(G,a,b,value=1) {assert.notEqual(a,b); G[a][b]=G[b][a]=value;}
function det(M) {
  const A=M.map(r=>r.map(BigInt)), n=A.length;
  let s=1n,d=1n;
  for(let i=0;i<n-1;i++) {
    const j=R(n-i).map(k=>k+i).find(k=>A[k][i]!==0n);
    if(j===undefined) return 0n;
    if(j!==i) { [A[i],A[j]]=[A[j],A[i]];s=-s; }
    const p=A[i][i];
    for(let j=i+1;j<n;j++) for(let k=i+1;k<n;k++) {
      const z=p*A[j][k]-A[j][i]*A[i][k];
      assert.equal(z%d,0n);
      A[j][k]=z/d;
    }
    for(let j=i+1;j<n;j++) A[j][i]=0n;
    d=p;
  }
  return s*A[n-1][n-1];
}
function fixture(name,B,changes,k,mu,lowWitness,rowWitness,deletionWitness) {
  const n=B.length,G=B.map(x=>x.slice()),deg=(A,x)=>A[x].reduce((t,v)=>t+v,0);
  for(const [a,b,v] of changes) {assert.equal(G[a][b],1-v); put(G,a,b,v);}
  const D=R(n).filter(x=>deg(G,x)<k),O=R(n).filter(x=>deg(G,x)===k);
  assert.deepEqual(D,lowWitness);
  const S=rowWitness.map(a=>D.map(b=>a==="sum"?1:Number(G[a][b])));
  const pd=det(S);
  assert(pd===1n||pd===-1n);
  const zeroColumn=D.find(b=>O.every(a=>!G[a][b]));
  assert(zeroColumn!==undefined); // Rank(X) is at most d-1, det shows equality.
  const privateDef=D.filter(b=>O.some(a=>G[a][b]&&D.every(c=>c===b||!G[a][c])));
  const M=D.map(a=>D.map(b=>B[a][b]-G[a][b]));
  const good=(A,a,b)=>A[a][b]+R(n).reduce((t,c)=>t+A[a][c]*A[b][c],0);
  const delta=D.map(x=>k-deg(G,x)), added=[],deleted=[];
  for(let a=0;a<n;a++) {
    assert.equal(deg(B,a),k);
    for(let b=0;b<n;b++) {
      if(a!==b) {
        assert.equal(good(B,a,b),mu);
        assert(good(G,a,b)<=mu);
        if(O.includes(a)&&O.includes(b)) assert.equal(good(G,a,b),mu);
        if(a<b&&B[a][b]!==G[a][b]) {
          assert(D.includes(a)&&D.includes(b));
          (B[a][b]?added:deleted).push([a,b]);
        }
      }
    }
  }
  for(let i=0;i<D.length;i++) {
    for(const a of O) assert.equal(D.reduce((t,b,j)=>t+G[a][b]*M[j][i],0),mu-good(G,a,D[i]));
    assert.equal(M[i].reduce((a,b)=>a+b,0),delta[i]);
    for(let j=0;j<D.length;j++) {
      const v=M[i][j]+R(D.length).reduce((t,r)=>t+G[D[i]][D[r]]*M[r][j]+M[i][r]*G[D[r]][D[j]]+M[i][r]*M[r][j],0);
      assert.equal(v,i===j?delta[i]:mu-good(G,D[i],D[j]));
    }
  }
  assert.deepEqual(deleted,deletionWitness);
  console.log(JSON.stringify({name,n,k,mu,delta,D,det:String(pd),zeroColumn,privateDef,added,deleted,checkedPairs:n*(n-1)/2}));
}
const pairMasks=[];
for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)pairMasks.push((1<<a)|(1<<b));
const P=empty(10);
for(const a of R(10))for(let b=a+1;b<10;b++) if(!(pairMasks[a]&pairMasks[b]))put(P,a,b);
fixture("Petersen center isolation",P,[[0,7,0],[0,8,0],[0,9,0]],3,1,[0,7,8,9],[1,2,3,"sum"],[]);

const H=empty(50),id=(t,i,j)=>25*t+5*i+mod(j,5);
for(const i of R(5)) for(const j of R(5)) {
  put(H,id(0,i,j),id(0,i,j+1));
  put(H,id(1,i,j),id(1,i,j+2));
  for(const z of R(5)) put(H,id(0,i,j),id(1,z,j+i*z));
}
const edits=R(50).flatMap(z=>[
  ...(H[0][z]&&z!==4?[[0,z,0]]:[]),
  ...(H[2][z]?[[2,z,0]]:[])
]);
edits.push([0,2,1]);
fixture("Hoffman-Singleton signed boundary",H,edits,7,1,
  [0,1,2,3,25,27,30,32,35,37,40,42,45,47],
  [4,5,6,7,8,9,10,11,12,13,26,28,29,"sum"],[[0,2]]);
console.log("All independent determinant and codegree audits passed.");
