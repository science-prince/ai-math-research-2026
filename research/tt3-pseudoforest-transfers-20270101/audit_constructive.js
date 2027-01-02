#!/usr/bin/env node
'use strict';
const A=require('node:assert/strict');
const rng=n=>[...Array(n).keys()], mod=(x,n)=>(x%n+n)%n;
const ip=(u,v,n)=>Math.min(u,v)*n+Math.max(u,v);
function *es(n){for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)yield [i,j];}
function cOdd(n,a,b){A.ok(n%2&&a!==b);return mod((a+b)*((n+1)/2),n);}
function cEven(n,a,b){return a===n-1?b:b===n-1?a:cOdd(n-1,a,b);}
function cols(n,a,b){return n%2?cOdd(n,a,b):cEven(n,a,b);}
const target=n=>Math.max(0,Math.ceil(n*(n-3)/6));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function orient(g,u,v){return g[u][v]===1;}
function trans(g,[a,b,c]){
 const d=orient(g,a,b),e=orient(g,b,c),f=orient(g,c,a);
 return !(d===e&&e===f);
}
function seeded(seed){
 return ()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
}
function graph(s,seed,cyclic=true){
 const N=s.reduce((a,b)=>a+b,0), labels=s.flatMap((m,i)=>Array(m).fill(i)),V=s.map((_,i)=>rng(N).filter(v=>labels[v]===i)),rnd=seeded(seed);
 const G=rng(N).map(()=>new Uint8Array(N));
 for(const [u,v] of es(N)){
   const i=labels[u],j=labels[v], b=i===j?((rnd()>>>22)&1):cyclic?(i+1)%s.length===j:i<j;
   G[u][v]=+b;G[v][u]=+!b;
 }
 return {G,V,labels};
}
function audit(G,P,checkLeaves=true){
 const n=G.length, seen=new Uint8Array(n*n);
 for(const t of P){
   A.equal(new Set(t).size,3);A.ok(trans(G,t),JSON.stringify(t));
   const [a,b,c]=t;
   for(const [u,v] of [[a,b],[a,c],[b,c]]){const p=ip(u,v,n);A.ok(!seen[p],JSON.stringify(t));seen[p]=1;}
 }
 if(!checkLeaves)return seen;
 const all=Array.from({length:n},()=>[]), rest=[];
 for(const [u,v] of es(n))if(!seen[ip(u,v,n)]){all[u].push(v);all[v].push(u);rest.push([u,v]);}
 const walked=new Set(), cc=[], cycleSizes=[];
 for(let i=0;i<n;i++)if(!walked.has(i)){
    let Q=[i],j=0,d=0;walked.add(i);
    for(;j<Q.length;j++){const u=Q[j];d+=all[u].length;for(const v of all[u])if(!walked.has(v)){Q.push(v);walked.add(v);}}
    cc.push([Q.length,d/2]);
    if(Q.length===d/2){
       const deg=all.map(a=>a.length), stack=Q.filter(v=>deg[v]===1);
       let kept=Q.length;
       while(stack.length){const u=stack.pop();if(deg[u]!==1)continue;deg[u]=0;kept--;
         for(const v of all[u])if(deg[v]){deg[v]--;if(deg[v]===1)stack.push(v);}
       }
       cycleSizes.push(kept);
    }
 }
 return {seen,rest,cc,cycleSizes,pseudo:cc.every(([v,e])=>v>=e)};
}
function internal(P,W,U,fun=cols){
 for(const [u,v] of es(W.length)){
   const w=U[fun(W.length,u,v)]; A.ok(w!==undefined);P.push([W[u],W[v],w]);
 }
}
// Auxiliary K_(m+2) colors, after removing the finite vertices 0 and 1.
function spareCycle(m){
 A.ok(m>=2&&m%2===0);
 const q=m+1, missing=Math.floor((q+1)/2), out=new Map(), vertices=rng(m).map(i=>i+2);
 for(const [i,x] of vertices.entries()){
   const a=cEven(m+2,x,0), b=cEven(m+2,x,1);
   A.ok(!out.has(a));out.set(a,{a,b,i});
 }
 let a=0, P=[];
 do{const e=out.get(a);A.ok(e);P.push(e);a=e.b;A.ok(P.length<=m);}while(a!==0);
 A.equal(P.length,m);A.ok(!P.some(x=>x.a===missing));
 return {q,missing,vertices,P};
}
function equitable(n){
 const W=[...es(n)].map(([a,b])=>[a,b,cols(n,a,b)]),size=rng(n).map(c=>W.filter(q=>q[2]===c).length);
 while(true){
   let i=0,j=0;
   for(const k of rng(n)){if(size[k]>size[i])i=k;if(size[k]<size[j])j=k;}
   if(size[i]-size[j]<=1)break;
   const adj=rng(n).map(()=>[]);
   for(const [k,[a,b,c]] of W.entries())if(c===i||c===j){adj[a].push(k);adj[b].push(k);}
   let changed=false, seen=new Set();
   for(let root=0;root<n&&!changed;root++)if(!seen.has(root)){
     const Q=[root],E=new Set();seen.add(root);
     for(let p=0;p<Q.length;p++)for(const k of adj[Q[p]]){
       E.add(k);const [a,b]=W[k], v=a===Q[p]?b:a;
       if(!seen.has(v)){seen.add(v);Q.push(v);}
     }
     let dif=0;for(const k of E)dif+=(W[k][2]===i?1:-1);
     if(dif===1){for(const k of E)W[k][2]=W[k][2]===i?j:i;size[i]--;size[j]++;changed=true;}
   }
   A.ok(changed);
 }
 for(const v of rng(n))A.equal(new Set(W.filter(([a,b])=>a===v||b===v).map(t=>t[2])).size,n-1);
 return {W,size};
}
// The low/high path formulas below are from Mosahab, DOI 10.2139/ssrn.7166164.
function cyclicRainbow(m){
 A.ok(m>=4&&m%2===0);
 const r=m/2, base={2:[2,0,1,3],3:[4,0,2,1,5,3],4:[0,3,1,7,2,4,6,5]};
 if(base[r])return base[r].map(x=>x+1);
 const small={3:[1,5,3,4],5:[2,9,3,7,6,8],6:[7,9,8,4,11,3,10],8:[10,12,11,5,15,6,13,4,14]};
 function high(x){
    if(small[x])return small[x].slice();
    const y=x-4;return high(y).map(v=>v+(v<y?2:6)).concat(y+2,2*y+7,y+1,2*y+6);
 }
 const h=high(r),l=[2*r-2,...rng(r).map(i=>i%2?r-2+(i+1)/2:i/2)];
 const w=l.concat(h.slice(1,-1)).map(x=>x+1);
 A.equal(w.length,m);A.equal(new Set(w).size,m);
 const colors=w.map((a,i)=>cOdd(m+1,a,w[(i+1)%m]));
 A.equal(new Set(colors).size,m);A.ok(!colors.includes(0));
 return w;
}
function tinyTwo(){
 // m=2, sizes 3,3,2. Only one internal arc per triple is allowed.
 const {V,labels}=graph([3,3,2],0);
 const L=V.flatMap((W,i)=>[...es(W.length)].map(([a,b])=>[W[a],W[b],rng(8).filter(v=>labels[v]!==i)]));
 const U=new Set(),P=[];
 function dfs(i){
   if(i===L.length)return true;
   const [a,b,R]=L[i];
   for(const w of R){
     const x=ip(a,w,8),y=ip(b,w,8);if(U.has(x)||U.has(y))continue;
     U.add(x);U.add(y);P.push([a,b,w]);if(dfs(i+1))return true;
     P.pop();U.delete(x);U.delete(y);
   }
   return false;
 }
 A.ok(dfs(0));return P;
}
function balanced(V,m,r){
 let [X,Y,Z]=V;const P=[];
 if((m%2===1)||!r){
   internal(P,X,Y);internal(P,Y,Z);internal(P,Z,X);
   return P;
 }
 if(r===2&&m===2)return tinyTwo();
 const spare=spareCycle(m), {q,missing,vertices,P:free}=spare, mMap=[];
 const Xzero=[...es(q)].filter(([a,b])=>cOdd(q,a,b)===0);
 A.equal(Xzero.length,m/2);
 if(r===1){
   const chosen=new Map(), busy=[];
   for(let i=0;i<m;i+=2){
     const f=free[i], [a,b]=Xzero[i/2];
     mMap[f.a]=a;mMap[f.b]=b;chosen.set(ip(a,b,q),f.i);busy.push(f.i);
   }
   mMap[missing]=0;A.equal(new Set(mMap).size,q);
   for(const [a,b] of es(q)){
     const c=cOdd(q,a,b);
     P.push([X[a],X[b],c?Y[c-1]:Z[chosen.get(ip(a,b,q))]]);
   }
   for(const [a,b] of es(m))P.push([Z[a],Z[b],X[mMap[cEven(m+2,vertices[a],vertices[b])]]]);
   const E=equitable(m), ap=[];
   const reduced=rng(m).filter(c=>E.size[c]===m/2-1),full=rng(m).filter(c=>E.size[c]===m/2);
   A.equal(reduced.length,m/2);A.equal(full.length,m/2);
   const rest=rng(m).filter(i=>!busy.includes(i));
   for(let i=0;i<m/2;i++){ap[reduced[i]]=busy[i];ap[full[i]]=rest[i];}
   for(const [a,b,c] of E.W)P.push([Y[a],Y[b],Z[ap[c]]]);
 }else{
   const W=cyclicRainbow(m), toZ=new Map(),toY=[],center=new Map();
   for(let i=0;i<m;i++){
     mMap[free[i].a]=W[i];toZ.set(ip(W[i],W[(i+1)%m],q),free[i].i);
   }
   mMap[missing]=0;A.equal(new Set(mMap).size,q);
   for(let i=0;i<m;i+=2){
     const a=W[i], c=cOdd(q,a,W[(i+1)%m]),d=cOdd(q,a,W[(i+m-1)%m]),[b,e]=Xzero[i/2];
     toY[c]=b;toY[d]=e;center.set(ip(b,e,q),a);
   }
   toY[0]=0;A.equal(new Set(toY).size,q);
   for(const [a,b] of es(q)){
      const k=ip(a,b,q);
      P.push([X[a],X[b],toZ.has(k)?Z[toZ.get(k)]:Y[toY[cOdd(q,a,b)]]]);
      const c=cOdd(q,a,b);
      P.push([Y[a],Y[b],c?Z[c-1]:X[center.get(k)]]);
   }
   for(const [a,b] of es(m))P.push([Z[a],Z[b],X[mMap[cEven(m+2,vertices[a],vertices[b])]]]);
 }
 return P;
}
function permutations3(x){return x.flatMap(a=>x.filter(v=>v!==a).map(b=>[a,b,x.find(v=>v!==a&&v!==b)]));}
function net(G){
 for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++){
   const L=[a,b,c], C=rng(6).filter(v=>!L.includes(v));
   for(const R of permutations3(L)){
      const P=C.map((z,i)=>[z,R[(i+1)%3],R[(i+2)%3]]);
      if(P.every(t=>trans(G,t)))return {P,C,R};
   }
 }
 throw new Error('no net');
}
function top6(bits){
 const G=rng(6).map(()=>new Uint8Array(6));
 for(const [i,[a,b]] of [...es(6)].entries()){G[a][b]=(bits>>i)&1;G[b][a]=1-G[a][b];}
 return G;
}
function liftNet(G,P,m,seed){
 const nx=net(G), {V,G:J}=graph(Array(6).fill(m),seed,false), Q=[];
 for(const [a,b] of es(6))for(const u of V[a])for(const v of V[b]){J[u][v]=G[a][b];J[v][u]=G[b][a];}
 for(const [a,b,c] of nx.P)for(const i of rng(m))for(const j of rng(m))Q.push([V[a][i],V[b][j],V[c][(i+j)%m]]);
 for(let i=0;i<3;i++){
   const a=nx.C[i],b=nx.C[(i+1)%3],d=nx.R[i];
   const U=m%2&&i===0?V[b].map((_,j)=>V[b][(j+1)%m]):V[b];
   internal(Q,V[a],U);internal(Q,V[d],V[a]);
 }
 const au=audit(J,Q);
 A.equal(Q.length,target(6*m));A.ok(au.pseudo);A.equal(au.cc.length,1);A.deepEqual(au.cycleSizes,[m%2?3*m:3]);
 return {N:m*6,tri:Q.length};
}
function flippedMatching(m,seed){
 A.ok(m%2);
 const {G,V}=graph([m,m,m],seed), P=[], gen=seeded(seed);
 for(let i=0;i<3;i++){
   const X=V[i],Y=V[(i+1)%3].slice();
   for(let j=m-1;j;j--){const b=gen()%(j+1);[Y[j],Y[b]]=[Y[b],Y[j]];}
   for(let j=0;j<m;j++){G[X[j]][Y[j]]^=1;G[Y[j]][X[j]]^=1;}
   internal(P,X,Y);
 }
 const a=audit(G,P);A.equal(P.length,target(3*m));A.ok(a.pseudo);
 return P.length;
}

function preserveMatch(P,X,Y,required){
 const m=X.length;
 A.ok(m%2||required.length<=m/2);
 let xMap=[],yMap=[],holes=[],E;
 if(m%2){
   E=[...es(m)].map(([a,b])=>[a,b,cOdd(m,a,b)]);
   holes=rng(m).map(i=>[i,i]);
 }else{
   const {W,size}=equitable(m);E=W;
   for(let c=0;c<m;c++)if(size[c]===m/2-1){
     const x=rng(m).find(x=>!W.some(([a,b,k])=>k===c&&(a===x||b===x)));
     A.ok(x!==undefined);holes.push([x,c]);
   }
 }
 for(const [j,[a,b]] of required.entries()){
   const [u,c]=holes[j];xMap[u]=a;yMap[c]=b;
 }
 function fill(M,X){
   const Q=X.filter(x=>!M.includes(x));let j=0;
   for(let i=0;i<m;i++)if(M[i]===undefined)M[i]=Q[j++];
   A.equal(j,Q.length);
 }
 fill(xMap,X);fill(yMap,Y);
 for(const [u,v,w] of E)P.push([xMap[u],xMap[v],yMap[w]]);
}
function flipExact(m,s,seed){
 const {G,V}=graph([m,m,m],seed), R=seeded(seed*137+7), parts=V.map(W=>{
   let Y=W.slice();
   for(let j=m-1;j;j--){const k=R()%(j+1);[Y[j],Y[k]]=[Y[k],Y[j]];}
   return Y;
 });
 const cross=rng(s).map(i=>parts.map(W=>W[i])),Q=[];
 for(const [a,b] of cross){G[a][b]^=1;G[b][a]^=1;}
 for(let i=0;i<3;i++)preserveMatch(Q,V[i],V[(i+1)%3],cross.map(t=>[t[i],t[(i+1)%3]]));
 A.equal(Q.length,target(3*m));
 Q.push(...cross);
 audit(G,Q,false);
 A.equal(Q.length,target(3*m)+s);
 return Q.length;
}
if(require.main===module||!require.main){
 let W=0,n=0,netnum=0,lit=0;
 for(let m=1;m<=64;m++)for(const r of [0,1,2])for(const dir of [false,true]){
   const s=rng(3).map(i=>m+(i<r)),{V,G,labels}=graph(s,90000+m+100*r,dir),P=balanced(V,m,r),b=audit(G,P);
   A.equal(P.length,target(3*m+r));
   for(const [u,v] of es(G.length))if(labels[u]===labels[v])A.ok(b.seen[ip(u,v,G.length)]);
   if(r!==2||(m%2===0&&m>2))A.ok(b.pseudo,[m,r,b.cc]);
   W+=P.length;n++;
 }
 for(let bits=0;bits<(1<<15);bits++){
    const G=top6(bits),{P}=net(G),b=audit(G,P);
    A.equal(P.length,3);A.ok(b.pseudo);A.deepEqual(b.cc,[[6,6]]);A.deepEqual(b.cycleSizes,[3]);netnum++;
 }
 for(let m=1;m<=24;m++)for(const seed of [0,1,3,14,21]){
   const T=liftNet(top6((seed*7919+m*353)&32767),null,m,seed);
   lit+=T.tri;
 }
 let fp=0;
 for(let m=1;m<=51;m+=2)for(let s=0;s<5;s++)fp+=flippedMatching(m,s+3511);
 let exactRuns=0,exactT=0;
 for(let m=1;m<=40;m++)for(const s of [...new Set([0,1,Math.floor(m/4),m%2?m:m/2])])for (let seed=0;seed<4;seed++){exactRuns++;exactT+=flipExact(m,s,seed);}
 console.log(JSON.stringify({exactRuns,exactT,balancedRuns:n,balancedTriples:W,allLabeledN6:netnum,sixWayLiftCount:120,sixWayLiftTriples:lit,flippedRuns:130,flippedTriples:fp,small8:tinyTwo()}));
}
module.exports={graph,balanced,audit,net,liftNet,top6,equitable,preserveMatch,cOdd,es,rng,seeded,target,internal};
