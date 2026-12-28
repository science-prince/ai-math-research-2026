'use strict';
const assert = require("node:assert/strict");
const limit=Number(process.argv[2]||1000000);
const Qmax=limit+1024;
assert(limit>=200&&Qmax<2**26);
const sieve=new Uint8Array(Qmax+1);
for(let i=2;i*i<=Qmax;i++)if(!sieve[i])for(let j=i*i;j<=Qmax;j+=i)sieve[j]=1;
const P=[];
for(let i=2;i<=Qmax;i++)if(!sieve[i])P.push(i);
let n=1;while(n<P.length)n*=2;
const tree=Array(2*n).fill(1n), D=Array(P.length);
for(let i=0;i<P.length;i++)tree[n+i]=BigInt(P[i]);
for(let i=n-1;i>=1;i--)tree[i]=tree[2*i]*tree[2*i+1];
function rem(i,x){
  if(i>=n){if(i-n<P.length)D[i-n]=Number(x);return;}
  let a=tree[2*i],b=tree[2*i+1];
  rem(2*i,x%a);rem(2*i+1,(x%b)*(a%b)%b);
}
rem(1,1n);
function mod(a,p){let x=a%p;return x<0?x+p:x}
function inv(a,p){let x=0,y=1,b=p;
 while(a){let k=Math.floor(b/a);[b,a]=[a,b-k*a];[x,y]=[y,x-k*y];}
 assert.equal(b,1);
 return mod(x,p);
}
const invD=P.map((q,i)=>inv(D[i],q));
function DPInvAt(i,t){
 const q=P[t];
 let R=invD[t];
 for(let k=i;k<t;k++)R=(R*P[k])%q;
 return R;
}
function allBad(i,t){
 const p=P[i],q=P[t],r=(p*DPInvAt(i,t))%q;
 const S=new Set();
 for(let s=1;s<=q-p;s++){
  const j=(r*inv(s,q))%q;
  if(j>0&&j<p)S.add(j);
 }
 return S;
}

let rowCount=0,pairs=0,strictPairs=0,wrapPairs=0,intervalPass=0,joint=0,strictRows=0,wrappedRows=0,wrappedWitnesses=0,singles=0,three=0;
let maxStrip={p:0,hits:0}, largestWidths={p:0,fraction:0};
for(let i=0;i+3<P.length;i++){
 const p=P[i];if(p<=199)continue;if(p>limit)break;
 const q=P[i+1],r=P[i+2],t=P[i+3],a=q-p,b=r-p,delta=r-q;
 const R1=p*DPInvAt(i,i+1)%q,R2=p*DPInvAt(i,i+2)%r;
 const M=q*r;
 assert(Number.isSafeInteger(M));
 const treeB=allBad(i,i+1);
 for(const j of treeB) if(R2*inv(j,r)%r>b) treeB.delete(j);
 const rayBag=new Set();let count=0;
 if(a*b*(p-1)*delta<M) strictRows++;else wrappedRows++;
 for(let s=1;s<=a;s++)for(let u=1;u<=b;u++){
   pairs++;
   const C=s*u*delta,X=u*R1*r,Y=s*R2*q,top=C*(p-1);
   assert(Number.isSafeInteger(X)&&Number.isSafeInteger(Y)&&Number.isSafeInteger(top));
   const ray=mod(X-Y,M),wrap=top>=M;
   if(!wrap){strictPairs++;if(ray===0||ray>top)continue;intervalPass++;count++}
   else wrapPairs++;
   for(let k=ray;k<=top;k+=M){
      if(k===0||k%C!==0)continue;
      const j=k/C;
      assert(0<j&&j<p);
      assert.equal(s*j%q,R1);assert.equal(u*j%r,R2);
      assert(!rayBag.has(j));rayBag.add(j);
      if(wrap)wrappedWitnesses++;
   }
 }
 assert.deepEqual(rayBag,treeB);
 joint+=rayBag.size;if(rayBag.size===1)singles++;
 const RT=p*DPInvAt(i,i+3)%t;
 for(const j of rayBag)if(RT*inv(j,t)%t<=t-p)three++;
 if(count>maxStrip.hits)maxStrip={p,hits:count};
 if((p-1)*a*b*delta/M>largestWidths.fraction)largestWidths={p,fraction:(p-1)*a*b*delta/M};
 rowCount++;
}
console.log(JSON.stringify({limit,rowCount,pairs,strictPairs,wrapPairs,intervalPass,joint,strictRows,wrappedRows,wrappedWitnesses,singles,three,maxStrip,largestWidths}));
