// Independent translated-edge partition and load-count audits. Node.js only.
"use strict";
const assert=require("node:assert/strict"), mod=(a,m)=>(a%m+m)%m;
const path=m=>Array.from({length:m},(_,i)=>[i,i+1]);
function choose(n,k) {
  let v=1n,n1=BigInt(n);
  for(let i=1n;i<=BigInt(k);i++) v=v*(n1-i+1n)/i;
  return v;
}
function gcd(a,b) {return b?gcd(b,a%b):a;}
function phi(a) {return Array.from({length:a},(_,i)=>i).filter(i=>gcd(i,a)===1).length;}
for(let m=0;m<=7;m++) {
  const M=2*m+1,h=Array(M).fill(0n);
  function rec(v,rem,residue) {
    if(v===m) {h[(residue+v*rem)%M]++;return;}
    for(let i=0;i<=rem;i++) rec(v+1,rem-i,(residue+v*i)%M);
  }
  rec(0,M,0);
  let rhs=0n;
  for(let d=1;d<=M;d++) if(M%d===0) rhs+=BigInt(phi(d))*choose((3*(M/d)-1)/2,M/d);
  assert.equal(h[0]*BigInt(M),rhs);
  assert.equal(h.reduce((a,b)=>a+b,0n),choose(M+m,M));
  assert(h.slice(1).every(r=>r<h[0]));
  console.log("independent composition loops",M,h.map(String).join(","));
}
function verifyTranslatePartition(name,L,add,base,ownedLabels) {
  assert.equal(ownedLabels.length,new Set(ownedLabels).size);
  assert.equal(base.length,(L-1)/2);
  const archive=new Int16Array(L*L);
  for(let g=0;g<L;g++) for(const [a,b] of base) {
    const u=add(a,g),v=add(b,g);
    assert.notEqual(u,v);
    archive[Math.min(u,v)*L+Math.max(u,v)]++;
  }
  let complete=0;
  for(let i=0;i<L;i++) for(let j=0;j<L;j++) {
    assert.equal(archive[i*L+j],i<j?1:0);
    complete+=archive[i*L+j];
  }
  assert.equal(complete,L*(L-1)/2);
  console.log(name,"order="+L,"base_vertices="+ownedLabels.length,"base_edges="+base.length,"translated_edges="+complete);
}
function depths(G,n) {
  const dep=[0],adj=Array.from({length:n+1},()=>[]),Q=[0];
  for(const [u,v] of G) {adj[u].push(v);adj[v].push(u);}
  for(let i=0;i<Q.length;i++) for(const w of adj[Q[i]]) if(dep[w]===undefined) {dep[w]=1+dep[Q[i]];Q.push(w);}
  assert.equal(Q.length,n+1);
  return dep;
}
function cyclic(U,b,n,modules,q,name) {
  const M=2*U.length+1,N=2*n+1,L=M*N,m=U.length;
  let loc=Array(M).fill(0),target=new Set(),load=new Map();
  for(let a=0;a<q;a++) {
    const r=[0,1,2].map(t=>m*(3*a+t)%M);
    for(let k=0;k<3;k++) {
      const j=r[k],p=r[(k+2)%3];
      assert(!target.has(j));target.add(j);
      loc[j]=mod(j-p,M);
    }
  }
  const skel=b.map(x=>N*x), result=U.map(([u,v])=>[skel[u],skel[v]]), used=[...skel];
  for(let j=0;j<M;j++) {
    const [modE,low]=modules[j],dep=depths(modE,n);
    load.set(loc[j],1+(load.get(loc[j])||0));
    const x=[loc[j]*N];
    assert(skel.includes(x[0]));
    for(let p=1;p<=n;p++) {
      x[p]=mod(low[p]+N*j*(dep[p]%2?1:2),L);
      used.push(x[p]);
    }
    for(const [u,v] of modE) result.push([x[u],x[v]]);
  }
  assert.equal(load.get(0),M-3*q);
  assert.equal(load.get(1),q);
  assert.equal(load.get(m),2*q);
  verifyTranslatePartition(name,L,(a,b)=>(a+b)%L,result,used);
}
const P=[[2,3],[1,3],[1,4],[0,4]],Q=[[2,3],[2,4],[1,4],[0,4]],labs=[0,1,2,3,4];
cyclic(path(4),[0,4,1,3,2],4,Array.from({length:9},(_,j)=>[j%2?Q:P,labs]),2,
       "heterogeneous Z81; varying nonisomorphic modules; support 3");
const T=[[0,1],[0,2],[0,3],[1,4],[2,5],[2,6],[6,7]],xt=[0,2,14,12,8,4,6,10];
cyclic(path(7),[0,7,1,6,2,5,3,4],7,Array.from({length:15},()=>[T,xt]),4,
       "unrestricted Z225; N=M=15; support 3");

{
  // A=Z3^2, B=Z9, C=Z27xZ3. i(u,v)=(9u,v), q(x,y)=x mod 9.
  const pairA=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]);
  const addA=(a,b,k=1)=>[mod(a[0]+k*b[0],3),mod(a[1]+k*b[1],3)];
  const enc=([x,y])=>3*x+y, inj=([a,b])=>[9*a,b], eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
  const S=[[0,0],[0,1],[1,0],[0,2],[1,2]];
  const cuts=path(4), skel=S.map(a=>enc(inj(a))), base=cuts.map(([u,v])=>[skel[u],skel[v]]);
  const addC=(a,b)=>enc([(Math.floor(a/3)+Math.floor(b/3))%27,(a%3+b%3)%3]);
  const used=[...skel],dep=depths(P,4);
  for(const j of pairA) {
    const root=j[0]===0?[0,1]:[0,0]; // pi(j)=j-root.
    assert(S.some(a=>eq(a,root)));
    const x=[enc(inj(root))];
    for(let w=1;w<5;w++) {
      const [u,v]=inj(addA([0,0],j,dep[w]%2?1:2));
      x[w]=enc([w+u,v]); // section s(w)=(w,0)
      used.push(x[w]);
    }
    for(const [u,v] of P) base.push([x[u],x[v]]);
  }
  for(let x=1;x<27;x+=9) assert.notEqual(mod(9*x,27),0); // no lift of generator 1 of order 9
  verifyTranslatePartition("nonsplit Z27xZ3 with A=Z3^2 and B=Z9",81,addC,base,used);
}
console.log("ALL TRANSLATED EDGES VERIFIED");
