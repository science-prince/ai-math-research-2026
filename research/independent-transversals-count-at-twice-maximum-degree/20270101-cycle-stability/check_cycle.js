"use strict";
const A = require("node:assert/strict");
let seed=331201; const rand=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%n;};
const sum=a=>a.reduce((s,v)=>s+v,0n), prod=a=>a.reduce((s,v)=>s*v,1n);
function path(a,f){
 let b=1n,c=a[0]??1n;
 for(let i=1;i<a.length;i++) [b,c]=[c,a[i]*c-f[i-1]*b];
 return c;
}
function cycle(a,f){
 const n=a.length;
 if(n===2)return a[0]*a[1]-f[0]-f[1];
 return path(a,f)-f[n-1]*path(a.slice(1,n-1),f.slice(1,n-2));
}
const sroot=(x,H)=>cycle(x.map(()=>H),x.map(v=>v*H));
let nt=0;
for(let n=3;n<=52;n++)for(let k=0;k<56;k++){
 const H=128n,N=BigInt(n),Hn=H**N,c=2n**(N-1n);
 let x=Array.from({length:n},(_,i)=>k===0?32n:k<6 && n%2===0?(i%2?32n+BigInt(k*5):32n-BigInt(k*5)):BigInt(rand(65)));
 for(let i=0;i<n;i++){const j=(i+1)%n;if(x[i]+x[j]>H/2n)x[j]=H/2n-x[i];}
 const d=x.map((v,i)=>H-x[(i+n-1)%n]-v);
 const w=x.map((v,i)=>x[(i+n-1)%n]*v);
 const ss=sum(d.map(v=>v-H/2n)),hh=sum(w.map(v=>H*H-16n*v));
 const z=sroot(x,H); A(z*c>=Hn);
 A.equal(z*c===Hn,x.every(v=>v===H/4n));
 if(n%2===0){
  for(let i=0;i<2;i++){
   const V=d.filter((_,j)=>j%2===i), E=w.filter((_,j)=>j%2!==i);
   if(i===1)E.push(E.shift()); // vertex 1 starts with through vertex 2
   A.equal(cycle(V,E)*H**(N/2n),z);
  }
  A(z*c*16n*H*H>=Hn*(16n*H*H+8n*H*N*ss+(2n*N-4n)*hh));
 }else{
  const V=Array.from({length:n},(_,i)=>d[2*i%n]);
  const E=Array.from({length:n},(_,i)=>w[(2*i+1)%n]);
  const P=prod(x);
  A.equal(z*z,(cycle(V,E)+2n*P)*Hn);
  A(z*z*c*c*4n*Hn>=Hn*Hn*(4n*Hn+4n*N*ss*H**(N-1n)+(N-3n)*(Hn-4n**N*P)));
 }
 nt++;
}
console.log("PASS general rational continuants, even compression, odd signed-square and quantitative bounds:",nt);
function ring(n,d){
 const r=2*d;
 return Array.from({length:n},()=>new Set(Array.from({length:d*d},(_,y)=>Math.floor(y/d)*r+d+y%d)));
}
function independent(E,d){
 const n=E.length, r=2*d;
 let total=0n;
 for(let st=0;st<r;st++){
  let v=Array(r).fill(0n);v[st]=1n;
  for(let i=0;i<n-1;i++){
   const q=Array(r).fill(sum(v));
   for(const e of E[i])q[e%r]-=v[Math.floor(e/r)];
   v=q;
  }
  let vfin=sum(v);
  for(const e of E[n-1])if(e%r===st)vfin-=v[Math.floor(e/r)];
  total+=vfin;
 }
 return total;
}
function splitDegrees(E,r) {
 const n=E.length;
 const a=E.map(()=>Array(r).fill(0)),b=E.map(()=>Array(r).fill(0));
 for(let i=0;i<n;i++)for(const e of E[i]){b[i][Math.floor(e/r)]++;a[(i+1)%n][e%r]++;}
 return [a,b];
}
function repair(E,d) {
 const r=2*d,n=E.length;const [a,b]=splitDegrees(E,r);
 const marks=a.map((row,i)=>row.map((u,j)=>b[i][j]>=u));
 const after=E.map((F,i)=>new Set([...F].filter(e=>marks[i][Math.floor(e/r)]&&!marks[(i+1)%n][e%r])));
 A(after.every(F=>2*F.size>=d*d));
 for(const row of marks){
  let c=row.filter(Boolean).length;
  for(let i=0;i<r&&c!==d;i++){
   if(c>d&&row[i]){row[i]=false;c--;}
   else if(c<d&&!row[i]){row[i]=true;c++;}
  }
  A.equal(c,d);
 }
 const S=E.map(()=>new Set());
 for(let i=0;i<n;i++)for(let a=0;a<r;a++)if(marks[i][a])for(let b=0;b<r;b++)if(!marks[(i+1)%n][b])S[i].add(a*r+b);
 const dist=E.reduce((acc,F,i)=>acc+[...F].filter(e=>!S[i].has(e)).length+[...S[i]].filter(e=>!F.has(e)).length,0);
 A.equal(independent(S,d),2n*BigInt(d)**BigInt(n));
 return dist;
}
function gcd(x,y){while(y)[x,y]=[y,x%y]; return x;}
function add([x,y],[a,b]){const u=x*b+a*y,v=y*b,g=gcd(u,v);return [u/g,v/g];}
let ns=0,near=0,worstNum=0,worstDen=1;
for(let n=3;n<=20;n++)for(const d of [2,5,24,35,44])for(let k=0;k<4;k++){
 const r=2*d,D=BigInt(d),N=BigInt(n),R=BigInt(r),H=R*R;
 if(d>=35&&k===3)continue;
 const E=ring(n,d);
 if(k===1)E[rand(n)].delete(rand(d)*r+d+rand(d));
 if(k===2){
  const i=rand(n),j=(i+n-1)%n;const u=rand(d),v=d+rand(d),a=d+rand(d),b=rand(d);
  E[j].delete(u*r+a);E[i].delete(b*r+v);
  E[j].add(u*r+b);E[i].add(a*r+v);
 }
 if(k===3){
  for(const e of E)e.clear();const deg=E.map(()=>Array(r).fill(0));
  for(let q=0;q<60*n*d*d;q++){
   const i=rand(n),j=(i+1)%n,a=rand(r),b=rand(r);
   if(deg[i][a]<d&&deg[j][b]<d&&!E[i].has(a*r+b)){E[i].add(a*r+b);deg[i][a]++;deg[j][b]++;}
  }
 }
 const base=2n*D**N,T=independent(E,d),ex=T-base;
 A(T>=base);
 if(k===0)A.equal(T,base);
 if(k===1)A.equal(ex,(N-1n)*D**(N-2n));
 if(k===2)A.equal(ex,2n*(N-2n)*(D-1n)*D**(N-3n));
 const x=E.map(F=>BigInt(F.size)), z=sroot(x,H);
 const [p,q]=splitDegrees(E,r);
 const [u,v]=p.map((a,i)=>[sum(a.map((l,j)=>BigInt(l*q[i][j]))),R*(H-x[(i+n-1)%n]-x[i])]).reduce(add,[0n,1n]);
 const krot=BigInt(Math.floor(n/3));
 A(T*H**N*N*v>=z*R**N*(N*v+krot*u));
 if(ex*256n<=base){
  const slackScaled=H*N/2n-2n*sum(x);
  const mixNum=sum(p.flatMap((a,i)=>a.map((l,j)=>BigInt(l*q[i][j]))));
  A(slackScaled*base<=ex*H);
  A(16n*mixNum*base<=41n*ex*R**3n);
  const dist=repair(E,d);
  A(BigInt(dist)*base<=468n*ex*D*D);
  if(ex>0n){
   near++;
   const ratio=Number(BigInt(dist)*base)/Number(ex*D*D);
   if(ratio>worstNum/worstDen){worstNum=ratio;worstDen=1;}
  }
 }
 ns++;
}
console.log("PASS independent BigInt trace, overlap product, exact one-edge/one-row formulas and ring repair:",ns,"graphs;",near,"nontrivial near-equality tests, max witnessed dist/(epsilon*d^2)",worstNum);
