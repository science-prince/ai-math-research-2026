#!/usr/bin/env node
'use strict';
const A=require('node:assert/strict');
const {graph,audit,equitable,internal,es,rng,seeded,target}=require('./audit_constructive.js');
const {exactEven}=require('./audit_even_saturated.js');
function extend(J,seed,mask){
 const n=J.length, G=rng(n+1).map(i=>{const W=new Uint8Array(n+1);if(i<n)W.set(J[i]);return W;}),r=seeded(seed+317);
 for(let u=0;u<n;u++){
    const b=mask===undefined?(r()>>>31):(mask>>u)&1;G[n][u]=b;G[u][n]=1-b;
 }
 return G;
}
function tri(G,a,b,c){return !(G[a][b]===G[b][c]&&G[b][c]===G[c][a]);}
function one(m,s,seed,mark){
 const x=3*m;
 if(m%2===0&&s>m/2){
   const k=m/2,{Q,G:J,V,H}=exactEven(m,s,seed,undefined,true),G=extend(J,seed,mark);
   const C=V[2].slice().sort((a,b)=>G[x][b]-G[x][a]||a-b), Bgroup=new Set(V[1]), Cgroup=new Set(C), entered=[],depart=[];
   for(const [a,b] of H.rest)if(Cgroup.has(a)||Cgroup.has(b)){
     const [u,v]=Cgroup.has(a)?[a,b]:[b,a];(Bgroup.has(v)?entered:depart).push(u);
   }
   A.equal(entered.length,k);A.equal(depart.length,k);
   const per=new Map(entered.concat(depart).map((u,i)=>[u,C[i]]));
   const z=u=>per.get(u)??u,P=Q.map(T=>T.map(z));
   const W=H.rest.map(([a,b])=>[z(a),z(b)]).filter(([a,b])=>tri(G,x,a,b));
   A.ok(W.length>=k);
   for(const [a,b] of W.slice(0,k))P.push([x,a,b]);
   A.equal(P.length,target(x+1));audit(G,P);
   return P.length;
 }
 const {G:J,V}=graph([m,m,m],seed), G=extend(J,seed,mark), ran=seeded(seed+513),P=[];
 const shuffled=V.map(W=>{const U=W.slice();for(let i=m-1;i;i--){let j=ran()%(i+1);[U[i],U[j]]=[U[j],U[i]];}return U;});
 for(let i=0;i<s;i++){const a=shuffled[0][i],b=shuffled[1][i];G[a][b]^=1;G[b][a]^=1;}
 if(m%2){
   const out=Array.from({length:3},()=>new Map());
   for(let i=0;i<s;i++)for(let j=0;j<3;j++)out[j].set(shuffled[j][i],shuffled[(j+1)%3][i]);
   const R=shuffled.map(X=>X.slice(s)),p=R.map(X=>X.filter(v=>G[x][v]).length),
       a=rng(3).find(i=>p[i]<=p[(i+1)%3]), b=(a+1)%3, c=(a+2)%3;
   const from=R[a].slice().sort((u,v)=>G[x][v]-G[x][u]), to=R[b].slice().sort((u,v)=>G[x][v]-G[x][u]),last=R[c];
   for(let i=0;i<from.length;i++){
     out[a].set(from[i],to[i]);out[b].set(to[i],last[i]);out[c].set(last[i],from[(i+1)%from.length]);
   }
   for(let i=0;i<3;i++)internal(P,V[i],V[i].map(u=>out[i].get(u)));
   for(let i=0;i<s;i++)P.push([shuffled[0][i],shuffled[1][i],shuffled[2][i]]);
   for(let i=0;i<from.length;i++)P.push([x,from[i],to[i]]);
   const H=audit(G,P);
   A.deepEqual(H.cc,[[3*m+1,3*m]]);
 }else{
   const k=m/2,F=equitable(m),def=rng(m).filter(d=>F.size[d]===k-1),good=rng(m).filter(d=>F.size[d]===k);
   // Prescribe the actual primaries of the first s pairs in A and B
   // so exactly the reversed A-to-B matching edges are central edges.
   const pairs=shuffled.map((U,j)=>{
     const Y=[],forced=j<2?s:0;
     const rest=U.slice(forced);
     for(let i=0;i<forced;i++)Y.push([U[i],rest.pop()]);
     for(let i=0;i<rest.length;i+=2){
        const a=rest[i],b=rest[i+1];Y.push(G[x][a]>=G[x][b]?[a,b]:[b,a]);
     }
     A.equal(Y.length,k);
     return Y;
   });
   for(let j=0;j<3;j++){
     const S=pairs[j], T=pairs[(j+1)%3],row=[],ap=[];
     for(let i=0;i<k;i++){
        const k0=def[i], [u,v]=rng(m).filter(w=>!F.W.some(([a,b,c])=>c===k0&&(a===w||b===w)));
        row[u]=S[i][0];row[v]=S[i][1];ap[k0]=T[i][0];ap[good[i]]=T[i][1];
     }
     for(const [a,b,c] of F.W)P.push([row[a],row[b],ap[c]]);
   }
   for(let j=0;j<k;j++){
     if(j<s)P.push(pairs.map(S=>S[j][0]));
     const w=rng(3).map(i=>[pairs[i][j][1],pairs[(i+1)%3][j][0]])
       .filter(([a,b])=>tri(G,x,a,b));
     const take=(j<s?1:2);A.ok(w.length>=take);
     for(const [a,b] of w.slice(0,take))P.push([x,a,b]);
   }
   audit(G,P);
 }
 A.equal(P.length,target(x+1));return P.length;
}
if(require.main===module||!require.main){
 let count=0,triples=0,sum=0;
 for(let m=1;m<=3;m++)for(let s=0;s<=m;s++)for(let mask=0;mask<(1<<(3*m));mask++){triples+=one(m,s,m*21+s,mask);count++;}
 for(let m=4;m<=36;m++)for(const s of [...new Set([0,1,m>>1,(m>>1)+1,m])])for(let seed=0;seed<4;seed++){
   triples+=one(m,s,m*seed+713);sum++;
 }
 console.log(JSON.stringify({allAttachmentsM1ToM3:count,sampleLarger:sum,validatedTriples:triples}));
}
