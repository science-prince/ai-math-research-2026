// Reproduce with Node >=18: node audit-upper.mjs
"use strict";
const ck=(b,m)=>{if(!b)throw Error(m);};
const bit=(M,u,i)=>M[u]>>i&1;
function add(M,u,i){M[u]|=1<<i;M[u^(1<<i)]|=1<<i;}
const syndrome=(x)=>{let s=0;for(let i=1;x;i++,x>>=1)if(x&1)s^=i;return s;};
const isCenter=x=>x===0||x===1||x===2;
const f=x=>(((x&1)^((x>>1)&1))===0)?1:2;
const goodH=(x,y)=>x===0||y===0||(!isCenter(x)&&y===f(x))||(!isCenter(y)&&x===f(y));
const parity=m=>{let p=0;while(m){p^=1;m&=m-1;}return p;};
function* host(d){for(let x=0;x<1<<d;x++)for(let i=0;i<d;i++)if(!(x>>i&1))yield [x,i];}
function witnesses(M,u,i,d){const v=u^(1<<i);const J=[];for(let j=0;j<d;j++)if(i!==j&&bit(M,u,j)&&bit(M,v,j)&&bit(M,u^(1<<j),i))J.push(j);return J;}
function squareCount(M,d){
 let s=0;
 for(let x=0;x<M.length;x++)for(let i=0;i<d;i++)if(!(x>>i&1)&&bit(M,x,i))
  for(let j=i+1;j<d;j++)if(!(x>>j&1)&&bit(M,x,j)&&bit(M,x^(1<<i),j)&&bit(M,x^(1<<j),i))s++;
 return s;
}
function factor(r){
 const N=1<<r,M=new Uint32Array(N);
 for(const [x,i] of host(r))if(goodH(syndrome(x),syndrome(x^(1<<i))))add(M,x,i);
 let edges=0,missingHub=0,checks=0;
 for(const [x,i] of host(r)){
  if(bit(M,x,i))edges++;
  else if(isCenter(syndrome(x))||isCenter(syndrome(x^(1<<i)))){
   ck(witnesses(M,x,i,r).length>0,"missing H hub edge saturates");missingHub++;
  }
 }
 for(let x=0;x<N;x++){
  const z=syndrome(x),S=[];
  for(let i=0;i<r;i++)if(bit(M,x,i))S.push(syndrome(x^(1<<i)));
  if(z!==0)ck(S.includes(0),"C dominates");
  if(z===0||!isCenter(z))ck(S.some(t=>t===1||t===2),"D dominates");
  if(!isCenter(z))ck(S.length===2&&S.includes(f(z)),"unique D neighbor");
  checks++;
 }
 ck(squareCount(M,r)===0,"factor square-free");
 ck(edges*(r+1)===(2*r-2)*N,"exact factor count");
 return {r,N,edges,missingHub,checks};
}
function largestP(d){let p=4;while(4*p-2<=d)p*=2;return p;}
function dims(d){
 const p=largestP(d);
 return d<3*p-2?[p-1,p-1]:[2*p-1,p-1];
}
function build(d,r,s){
 const N=1<<d,M=new Uint32Array(N),a=(1<<r)-1,b=(1<<s)-1;
 const sx=[],sy=[],du=[];
 for(let v=0;v<N;v++){
  sx.push(syndrome(v&a));sy.push(syndrome((v>>r)&b));
  du.push(isCenter(sx[v])&&isCenter(sy[v]));
 }
 let base=0,added=0,rawMissing=0,blockedD=0,post=0;
 for(const [v,i] of host(d)){
  const w=v^(1<<i);
  if(du[v]||du[w])continue;
  let ok=false;
  if(i<r&&!isCenter(sy[v]))ok=goodH(sx[v],sx[w]);
  if(i>=r&&i<r+s&&!isCenter(sx[v]))ok=goodH(sy[v],sy[w]);
  if(i>=r&&isCenter(sx[v])&&(sx[v]===0?0:1)===parity(v>>r))ok=true;
  if((i<r||i>=r+s)&&isCenter(sy[v])){
   const rema=(v&a)|((v>>(r+s))<<r);
   if((sy[v]===0?0:1)===parity(rema))ok=true;
  }
  if(ok){add(M,v,i);base++;}
 }
 ck(squareCount(M,d)===0,"base graph no square");
 for(const [v,i] of host(d))if(!bit(M,v,i)){
  if(du[v]||du[v^(1<<i)])blockedD++;
  else{ck(witnesses(M,v,i,d).length>0,"all off-exception missing pairs satisfied");rawMissing++;}
 }
 ck(blockedD*(r+1)*(s+1)<=9*d*N,"exception incidence bound");
 // Combined upper bound counted before deletions, cleared of denominators.
 const p=r+1,q=s+1;
 const ub=(16*p*q-16*p-16*q + 3*(d-r)*q+3*(d-s)*p)*N;
 ck(4*p*q*base<=ub,"base count upper");
 for(const [v,i] of host(d))if((du[v]||du[v^(1<<i)])&&!witnesses(M,v,i,d).length){
  ck(!bit(M,v,i),"only add a new exception edge");add(M,v,i);added++;
 }
 ck(squareCount(M,d)===0,"completed graph no square");
 for(const [v,i] of host(d))if(!bit(M,v,i)){ck(witnesses(M,v,i,d).length>0,"all final missing arcs saturated");post++;}
 ck(base+added+post===N*d/2,"global count");
 return {d,r,s,base,rawMissing,blockedD,added,total:base+added,post};
}
const fs=[3,7,15].map(factor),cs=[];
for(let d=6;d<=18;d++){const [r,s]=dims(d);cs.push(build(d,r,s));}
for(const [d,r,s] of [[10,3,7],[10,7,3],[12,3,7],[15,3,7],[16,3,7],[18,7,7],[18,15,3]])cs.push(build(d,r,s));
let dimChecks=0,maxBound=0;
for(let p=4;p<=2**20;p*=2){
 const d0=[2*p-2,3*p-3,3*p-2,4*p-3];
 for(let i=0;i<d0.length;i++){
  const d=d0[i], [r,s]=dims(d), a=r+1,b=s+1;
  ck(r+s<=d&&a>=4&&b>=4,"safe residual dimension");
  const numer=16*a*b-16*a-16*b+3*(d-r)*b+3*(d-s)*a+36*d;
  const B=4*a*b;
  ck(numer*p<=(7*p+16)*B,"dimension rounding bound");
  maxBound=Math.max(maxBound,numer/B);dimChecks++;
 }
}
console.log("factors",JSON.stringify(fs));
console.log("products",JSON.stringify(cs));
console.log("large dimension thresholds",JSON.stringify({dimChecks,maxBound}));
