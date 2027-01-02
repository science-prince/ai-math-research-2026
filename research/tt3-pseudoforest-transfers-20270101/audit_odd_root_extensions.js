#!/usr/bin/env node
'use strict';
const A=require('node:assert/strict');
const {graph,audit,internal,es,rng,seeded,target}=require('./audit_constructive.js');
const TT=(G,a,b,c)=>G[a][b]!==G[b][c]||G[b][c]!==G[c][a];
function build(m,r,seed,mask,extra=0,s=0){
 const {G:H,V}=graph([m,m,m],seed),N=3*m, ran=seeded(seed+823);
 const T=rng(N+r).map(a=>{const z=new Uint8Array(N+r);if(a<N)z.set(H[a]);return z;});
 const perm=V.map(W=>{const y=W.slice();for(let i=y.length-1;i>0;i--){const j=ran()%(i+1);[y[i],y[j]]=[y[j],y[i]];}return y;});
 for(let j=0;j<r;j++)for(let u=0;u<N;u++){
   const b=mask?mask[j]>>u&1:ran()>>>31;T[N+j][u]=b;T[u][N+j]=1-b;
 }
 let j=0;for(const [a,b] of es(r)){const bit=extra>>j++&1;T[N+a][N+b]=bit;T[N+b][N+a]=1-bit;}
 for(let i=0;i<s;i++){const a=perm[0][i],b=perm[1][i];T[a][b]^=1;T[b][a]^=1;}
 return {G:T,V,W:perm};
}
function internalPack(V,W){
 const P=[];
 for(let j=0;j<3;j++){
   const map=new Map(W[j].map((u,i)=>[u,W[(j+1)%3][i]]));
   internal(P,V[j],V[j].map(x=>map.get(x)));
 }
 return P;
}
function available(G,c,x){
 const E=[[c[0],c[1]],[c[1],c[2]],[c[2],c[0]]];
 return E.map((p,i)=>[i,p]).filter(([,p])=>TT(G,x,...p)).map(([i])=>i);
}
function pack2(G,V,W,s){
 const m=V[0].length,x=3*m,y=x+1;A.ok(m%2);
 const marked=[];
 for(let i=0;i<s;i++)if(G[x][W[0][i]]===0&&G[y][W[0][i]]===0&&G[x][W[1][i]]===1&&G[y][W[1][i]]===1)marked.push(i);
 const nD=W[2].filter(c=>G[x][c]!==G[y][c]).length;
 if(marked.length>nD+1)return {ok:false,d:marked.length,z:nD};
 const C=Array(m),S=new Set();
 const diff=W[2].filter(c=>G[x][c]!==G[y][c]);
 for(let i=0;i<Math.min(diff.length,marked.length);i++){C[marked[i]]=diff[i];S.add(diff[i]);}
 const remaining=W[2].filter(c=>!S.has(c));for(let i=0;i<m;i++)if(C[i]===undefined)C[i]=remaining.pop();
 const P=internalPack(V,[W[0],W[1],C]);let pair=0;
 for(let i=0;i<m;i++){
   const c=[W[0][i],W[1][i],C[i]],E=c.map((u,j)=>[u,c[(j+1)%3]]),A0=available(G,c,x),A1=available(G,c,y);
   let s=null;
   for(const a of A0)for(const b of A1)if(a!==b&&!s)s=[a,b];
   if(s){P.push([x,...E[s[0]]],[y,...E[s[1]]]);continue;}
   A.equal(++pair,1);A.equal(i,marked[nD]);
   A.equal(A0.length,1);A.deepEqual(A0,A1);
   const e=E[A0[0]],v=c.find(t=>!e.includes(t));
   A.equal(G[x][v],G[y][v]);
   P.push([x,...e],[x,y,v]);
 }
 A.equal(P.length,target(3*m+2));audit(G,P,false);
 return {ok:true,d:marked.length,z:nD,pair,count:P.length};
}
function pack3(G,V){
 const m=V[0].length,R=rng(3).map(j=>3*m+j);A.ok(m%2);
 const code=u=>R.reduce((z,x)=>z+G[x][u],0);
 const W=V.map(Q=>Q.slice().sort((u,v)=>code(v)-code(u)||u-v));
 const p=W.map(Q=>Q.filter(u=>code(u)===3).length),q=W.map(Q=>Q.filter(u=>code(u)===0).length);
 const D=p.reduce((z,k,j)=>z+Math.max(0,k+q[(j+1)%3]-m),0);
 if(D>3)return {ok:false,D};
 const P=internalPack(V,W),pairArcs=[...es(3)];let repaired=0;
 for(let i=0;i<m;i++){
   const C=W.map(Q=>Q[i]),E=C.map((u,j)=>[u,C[(j+1)%3]]),Md=R.map(x=>available(G,C,x));
   let s=null;
   for(const a of Md[0])for(const b of Md[1])for(const c of Md[2])if(new Set([a,b,c]).size===3&&!s)s=[a,b,c];
   if(s){for(let j=0;j<3;j++)P.push([R[j],...E[s[j]]]);continue;}
   A.equal(Md[0].length,2);A.deepEqual(Md[0],Md[1]);A.deepEqual(Md[1],Md[2]);
   const j=rng(3).find(k=>!Md[0].includes(k)),[a,b]=pairArcs[repaired++],c=3-a-b;
   const tail=C[j];A.ok(R.every(x=>G[x][tail]===1));
   P.push([R[a],R[b],tail],[R[a],...E[(j+1)%3]],[R[c],...E[(j+2)%3]]);
 }
 A.equal(repaired,D);A.equal(P.length,target(3*m+3));audit(G,P,false);
 return {ok:true,D,count:P.length};
}
const s2={yes:0,no:0,usedXY:0,T:0},s3={yes:0,no:0,used:[0,0,0,0],T:0},literalm1=[0,0], byM={};
function add2(m,s,r,mask,ex){
 const U=build(m,2,r,mask,ex,s),q=pack2(U.G,U.V,U.W,s);s2.yes+=q.ok;s2.no+=!q.ok;
 if(q.ok){s2.usedXY+=q.pair;s2.T+=q.count;}if(m===1){A.ok(q.ok);literalm1[0]++;}
}
function add3(m,r,mask,ex){
 const U=build(m,3,r,mask,ex),q=pack3(U.G,U.V);s3.yes+=q.ok;s3.no+=!q.ok;
 if(q.ok){s3.used[q.D]++;s3.T+=q.count;}if(m===1){A.ok(q.ok);literalm1[1]++;}
 if(m===3)A.ok(q.ok);
}
for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let ex=0;ex<2;ex++)for(let s=0;s<2;s++)add2(1,s,7,[a,b],ex);
for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++)for(let ex=0;ex<8;ex++)add3(1,0,[a,b,c],ex);
const RAND=seeded(256381);
for(const m of [3,5,7,9,11,13,17,21,29,41]){
 const N=3*m;
 for(let j=0;j<146;j++){
   const scale=j%8;
   const masks=rng(3).map(q=>rng(N).map(i=>scale<=2? +((i/m|0)===scale):RAND()>>>31));
   function custom(r,flipped){
      const U=build(m,r,RAND(),null,RAND()&7,flipped);
      for(let j=0;j<r;j++)for(let i=0;i<N;i++){U.G[N+j][i]=masks[j][i];U.G[i][N+j]=1-masks[j][i];}
      return U;
   }
   const s=RAND()%(m+1),U=custom(2,s),q2=pack2(U.G,U.V,U.W,s);s2.yes+=q2.ok;s2.no+=!q2.ok;if(q2.ok){s2.usedXY+=q2.pair;s2.T+=q2.count;}
   const v=custom(3,0),q3=pack3(v.G,v.V);s3.yes+=q3.ok;s3.no+=!q3.ok;
   if(q3.ok){s3.used[q3.D]++;s3.T+=q3.count;}if(m===3)A.ok(q3.ok);
 }
}
console.log(JSON.stringify({literalm1,two:s2,three:s3,total:s2.T+s3.T}));
