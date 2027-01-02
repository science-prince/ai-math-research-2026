#!/usr/bin/env node
'use strict';
const A=require('node:assert/strict');
const {graph,audit,equitable,preserveMatch,cOdd,es,rng,seeded,target}=require('./audit_constructive.js');
function fill(out,X){
 const R=X.filter(x=>!out.includes(x));let i=0;
 for(let j=0;j<X.length;j++)if(out[j]===undefined)out[j]=R[i++];
 A.equal(i,R.length);
}
function L(k){
 if(k%2||k===2)return {matrix:(i,j)=>(i+j)%k,diag:rng(k).map(i=>[i,i])};
 const q=k-1;
 // Prolong the cyclic square of odd order on its main diagonal; the
 // offset-one transversal survives and extends through the new cell.
 const matrix=(i,j)=>i===q?(j===q?q:(2*j)%q):j===q?(2*i)%q:i===j?q:(i+j)%q;
 return {matrix,diag:rng(q).map(i=>[i,(i+1)%q]).concat([[q,q]])};
}
function exactEven(m,s,seed,override,details=false){
 A.ok(m%2===0 && m/2<s && s<=m);
 const k=m/2, t=s-k;
 const {G,V}=graph([m,m,m],seed), [X,B,C]=V;
 const rnd=seeded(7793+seed*61);
 function shuf(W){const U=W.slice();for(let j=U.length-1;j;j--){const b=rnd()%(j+1);[U[j],U[b]]=[U[b],U[j]];}return U;}
 const a=shuf(X).slice(0,s), b=shuf(B).slice(0,s), c=shuf(C),flip=new Map(a.map((v,i)=>[v,b[i]]));
 if(override!==undefined){
   for(const [i,[u,v]] of [...es(m)].entries()){G[X[u]][X[v]]=(override>>i)&1;G[X[v]][X[u]]=1-G[X[u]][X[v]];}
 }
 for(const [i,v] of a.entries()){G[v][b[i]]^=1;G[b[i]][v]^=1;}
 let Dm=[],R=[],S,T;
 let exceptional=k===2&&t===2;
 if(exceptional){
   let path=null;
   for(const r of X)for(const u of X)for(const v of X)if(r!==v&&G[r][u]&&G[u][v])path??=[r,u,v];
   A.ok(path);
   const [r,u,v]=path,w=X.find(x=>!path.includes(x));
   R=[r,w];S=[u,w];T=[v,r];Dm=[[r,u],[u,v]];
 }else{
   for(let i=0;i<t;i++){
      const u=a[2*i],v=a[2*i+1];
      Dm.push(G[u][v]?[u,v]:[v,u]);
   }
   R=Dm.map(x=>x[0]).concat(a.slice(2*t));A.equal(R.length,k);
   if(k%2){S=R.slice();T=X.filter(v=>!R.includes(v));}
   else{
      S=[];T=[];
      Dm.forEach(([w,u],i)=>{if(i%2){T.push(w);S.push(u);}else{S.push(w);T.push(u);}});
      for(const v of a.slice(2*t))(S.filter(x=>R.includes(x)).length<k/2?S:T).push(v);
      for(const v of X)if(!S.includes(v)&&!T.includes(v))(S.length<k?S:T).push(v);
      A.equal(S.length,k);A.equal(T.length,k);
      A.equal(S.filter(x=>R.includes(x)).length,k/2);
      A.equal(T.filter(x=>R.includes(x)).length,k/2);
   }
 }
 // The deficient colours miss one vertex of R; record its B-apex.
 const apD=[],innerA=[];
 if(k%2){
   for(const [i,j] of es(k)){
      const d=cOdd(k,i,j);
      innerA.push([S[i],S[j],d],[T[i],T[j],d]);
   }
   for(const i of rng(k))apD[i]=flip.get(S[i]);
 }else{
   const {W,size}=equitable(k);
   const partial=rng(k).filter(i=>size[i]<k/2),full=rng(k).filter(i=>size[i]===k/2);
   A.equal(partial.length,k/2);A.equal(full.length,k/2);
   for(const [side,U] of [S,T].entries()){
      const loc=[],labels=[], reserved=U.filter(v=>R.includes(v)),other=U.filter(v=>!R.includes(v));
      for(let j=0;j<k/2;j++){
        labels[partial[j]]=side*k/2+j;labels[full[j]]=(1-side)*k/2+j;
        const pair=rng(k).filter(i=>!W.some(([a,b,c])=>c===partial[j]&&(a===i||b===i)));
        A.equal(pair.length,2);
        loc[pair[0]]=reserved[j];loc[pair[1]]=other[j];
        apD[labels[partial[j]]]=flip.get(reserved[j]);
      }
      A.equal(new Set(loc).size,k);
      for(const [a,b,c] of W)innerA.push([loc[a],loc[b],labels[c]]);
   }
 }
 A.equal(new Set(apD).size,k);
 // Perfect colours live on the bipartite cross S×T only.
 const {matrix,diag}=L(k), us=[],vs=[],apP=[];
 if(!exceptional){
   for(const [z,[w,u]] of Dm.entries()){
     const [r,c]=diag[z], [a,b]=S.includes(w)?[w,u]:[u,w];
     assertPresent(S,a);assertPresent(T,b);us[r]=a;vs[c]=b;
   }
   fill(us,S);fill(vs,T);
 }else{us.push(...S);vs.push(...T);}
 function assertPresent(Q,v){A.ok(Q.includes(v));}
 for(const [w,u] of Dm){
   const i=us.indexOf(w)>=0?us.indexOf(w):us.indexOf(u), j=vs.indexOf(w)>=0?vs.indexOf(w):vs.indexOf(u);
   A.ok(i>=0&&j>=0);
   const p=matrix(i,j);A.equal(apP[p],undefined);apP[p]=flip.get(u);
 }
 fill(apP,B.filter(v=>!apD.includes(v)));
 const Q=innerA.map(([u,v,d])=>[u,v,apD[d]]);
 for(let i=0;i<k;i++)for(let j=0;j<k;j++)Q.push([us[i],vs[j],apP[matrix(i,j)]]);
 const Xall=R.map((u,i)=>[u,flip.get(u),c[i]]);
 preserveMatch(Q,B,C,Xall.map(t=>[t[1],t[2]]));
 preserveMatch(Q,C,X,Xall.map(t=>[t[2],t[0]]));
 A.equal(Q.length,target(3*m));
 Q.push(...Xall);
 const H=audit(G,Q);
 A.equal(Q.length,target(3*m)+k);
 A.ok(H.cc.every(([a,b])=>a===2&&b===1)); // equality forces a perfect matching leave
 return details?{Q,G,V,H}:Q.length;
}
if(require.main===module||!require.main){
 let cases=0,tr=0;
 for(let m=2;m<=28;m+=2)
   for(const s of [...new Set([m/2+1,m/2+Math.ceil(m/4),m])])
     for(let seed=1;seed<=5;seed++){cases++;tr+=exactEven(m,s,400+seed);}
 for(let mask=0;mask<64;mask++){cases++;tr+=exactEven(4,4,713,mask);}
 console.log(JSON.stringify({wholeEvenSaturated:cases,tr,worstM4AllInternalOrientations:64}));
}

module.exports={exactEven};
