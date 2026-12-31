// Independent exact inverse-CRT verifier and big integer recurrence audit.
"use strict";
const assert=require("node:assert/strict");
const mod=(a,m)=>(a%m+m)%m;
function inv(a,p) {
  if(p===1)return 0;
  let x=a%p,y=p,u=1,v=0;
  while(y!==0){
    const q=Math.floor(x/y);
    [x,y]=[y,x-q*y];
    [u,v]=[v,u-q*v];
  }
  assert.equal(x,1);
  return mod(u,p);
}
function verify(n,p,q,t,expected) {
  const P=p*q,U=Math.floor(n*n/P), e=q*inv(q,p), f=p*inv(p,q);
  const sqrtCut=Math.floor(Math.sqrt(P-1));
  const first=new Set(),second=new Set(),basis=new Set([0]);
  for(let a=0;a<p;a++)first.add(mod((a*a%p)*e,P));
  for(let b=0;b<q;b++)second.add(mod((b*b%q)*f,P));
  for(let h=0;h<=Math.floor(U/t);h++)for(const a of first)basis.add(a+P*t*h);
  for(let l=0;l<t;l++)for(const b of second)basis.add(b+P*l);
  for(let k=1;k<=sqrtCut;k++)basis.add(k*k);
  let carries=0,min=U,max=0;
  for(let k=1;k<=n;k++){
    const x=k*k;
    if(k<=sqrtCut){assert(basis.has(x));assert(basis.has(0));continue;}
    const a=mod((x%p)*e,P),b=mod((x%q)*f,P);
    assert(first.has(a)&&second.has(b));
    const c=Number(a+b>=P),u=Math.floor(x/P)-c;
    min=Math.min(min,u);max=Math.max(max,u);carries+=c;
    assert(u>=0&&u<=U&&mod(a+b,P)===x%P);
    const h=Math.floor(u/t),l=u%t;
    const A=a+P*t*h,B=b+P*l;
    assert(A>=0&&B>=0&&basis.has(A)&&basis.has(B)&&A+B===x);
  }
  assert.equal(basis.size,expected);
  console.log(JSON.stringify({n,P,p,q,t,min,max,carries,basis:basis.size,verifiedSquares:n}));
}
verify(1000,55,273,4,649);
verify(10000,273,935,12,4295);
verify(100000,935,5187,24,29571);
verify(100000,1001,12240,19,18925);

// Independent breadth-level enumeration of all odd, squarefree one-ended moduli
// whose residue counts can be below the incumbent. n=10,000 demonstration.
{
  const n=10000, bound=2*(n+1), mark=new Uint8Array(bound+1),primes=[];
  for(let p=2;p<=bound;p++){
    if(mark[p])continue;
    for(let k=p*p;k<=bound;k+=p)mark[k]=1;
    if(p%2!==0)primes.push(BigInt(p));
  }
  let best=BigInt(n+1),winner=1n, layer=[[0,1n,1n]], depths=[];
  while(layer.length){
    const next=[];
    for(const [offset,P,R] of layer){
      const cost=R+BigInt(n)**2n/P;
      if(cost<best){best=cost;winner=P;}
      for(let j=offset;j<primes.length;j++){
        const p=primes[j],Rp=R*(p+1n)/2n;
        if(Rp>=best)break;
        next.push([j+1,P*p,Rp]);
      }
    }
    depths.push(layer.length);
    layer=next;
  }
  assert.equal(best,4973n);
  assert.equal(winner,40755n);
  console.log("exact squarefree old comparison by breadth levels",best.toString(),winner.toString(),depths.join(","));
}

// Finite bounds evaluated from the recursion (certificate, not materialized bases).
const primes=[];
for(let p=3;p<=2000;p+=2)if(primes.every(q=>q*q>p||p%q!==0))primes.push(p);
function sqrt(n){
  if(n===0n)return 0n;
  let h=1n<<BigInt(Math.ceil(n.toString(2).length/2)),l=0n;
  while(h-l>1n){
    const m=(l+h)/2n;
    if(m*m<=n)l=m;else h=m;
  }
  return h*h<=n?h:l;
}
function ceilSqrtFraction(a,b) {
  if(a===0n)return 1n;
  const t=sqrt(a/b);
  return t*t*b===a?t:t+1n;
}
function solve(n){
  if(n===0n)return {size:0n,d:0,p:1n,n0:0n,primes:0};
  const L=BigInt(n.toString(2).length);
  const allowed=n*n/L**4n;
  let p=1n,A=1n,B=1n,k=0;
  for(const q of primes.map(BigInt)){
    if(p*q>allowed)break;
    p*=q;
    if(A<=B)A*=((q+1n)/2n); else B*=((q+1n)/2n);
    k++;
  }
  assert(k<primes.length);
  if(p===1n)return {size:n+1n,d:0,p:1n,n0:0n,primes:0};
  const n0=sqrt(p-1n),U=n*n/p;
  assert(n0<n&&n0*L*L<=n);
  const t=ceilSqrtFraction(A*U,B);
  const child=solve(n0), size=A*(U/t+1n)+B*t+child.size;
  return {size:size<n+1n?size:n+1n,d:1+child.d,p,n0,primes:k};
}
for(const z of [6n,12n,30n,60n]){
  const n=10n**z,o=solve(n);
  console.log("recursion integer certificate",z.toString(),o.size.toString(),o.d,o.p.toString(),o.n0.toString(),o.primes);
}

// All-positive-moduli enumeration, independently breadth-by-prime-power.
function unitQR(p,b) {
  if(p===2n) return 2n**BigInt(Math.max(0,b-3));
  return (p-1n)*p**BigInt(b-1)/2n;
}
function primePowerQR(p,a) {
  let z=1n;
  for(let b=a;b>0;b-=2)z+=unitQR(p,b);
  return z;
}
function allModuli(n,expected,Pexpected) {
  const fence=2*(n+1),flag=new Uint8Array(fence+1),ps=[];
  for(let p=2;p<=fence;p++) {
    if(flag[p])continue;
    ps.push(BigInt(p));
    for(let v=p*p;v<=fence;v+=p)flag[v]=1;
  }
  let best=BigInt(n+1),winner=1n;
  let L=[[0,1n,1n]], levels=[];
  const N=BigInt(n)**2n,M=BigInt(n+1)**2n;
  while(L.length) {
    const next=[];
    for(const [start,P,R] of L) {
      const val=R+N/P;
      if(val<best){best=val;winner=P;}
      for(let i=start;i<ps.length;i++){
        const p=ps[i], b=primePowerQR(p,1);
        if(R*b>=best)break;
        for(let a=1,pow=p;P*pow<=M;pow*=p,a++){
          const r=R*primePowerQR(p,a);
          if(r>=best)break;
          next.push([i+1,P*pow,r]);
        }
      }
    }
    levels.push(L.length);
    L=next;
  }
  assert.equal(best,BigInt(expected));
  assert.equal(winner,BigInt(Pexpected));
  console.log("all positive moduli exact",n,best.toString(),winner.toString(),"rigorous modulus cap",M.toString(),"levels",levels.join(","));
}
allModuli(10000,2870,65520);
allModuli(100000,20978,942480);
