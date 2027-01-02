#!/usr/bin/env node
'use strict';
// Exact prefix rank for each wide right strip, never builds its vast word.
const BIG=550;
const R=[0n,6n,28n], W=[0n,0n,7n];
for(let k=3;k<=BIG;k++){
  const v=1n<<BigInt(k);R[k]=v*(R[k-1]+1n);W[k]=R[k-1]+1n;
}
const MEM=Array.from({length:BIG+1},()=>new Map());
const ceil3=x=>(x+2n)/3n;
function rank(k,s){
  if(s<0n||s>W[k])throw Error('domain '+k+' '+s);
  if(s===0n)return 0n;
  if(k===2)return s-s/3n;
  if(MEM[k].has(s))return MEM[k].get(s);
  const v=1n<<BigInt(k), q=s/v, r=s%v;
  const c=rank(k-1,q), odd=c%2n;
  let t, last=false;
  if(r>0n){
    const b=rank(k-1,q+1n)-c;
    if(b!==0n&&b!==1n)throw Error('invalid high bit');
    t=v*odd+r*b;
    last=b===1n&&(t-1n)%3n===0n;
  } else {
    t=v*odd;
    const b=c-rank(k-1,q-1n);
    if(b!==0n&&b!==1n)throw Error('invalid high bit');
    const span=odd===1n?v:2n*v;
    last=b===1n&&(span-1n)%3n===0n;
  }
  const ans=2n*((c/2n)*ceil3(2n*v)+ceil3(t))-BigInt(last);
  MEM[k].set(s,ans);
  return ans;
}
// Separate direct recurrence checks every compression rank in the small strips.
const N=Number(R[6]+W[6]);
const a=new Uint8Array(N+1);
a[1]=a[2]=1;
for(let i=3,x=1,y=1;i<=N;i++){
  const z=x+y;if(z>=256)throw Error('byte overflow');
  a[i]=z;x=y;y=a[Math.floor(i/z)];
}
let checked=0;
for(let k=2;k<=6;k++){
  const v=2**k,start=Number(R[k]), w=Number(W[k]);let n=0;
  for(let s=0;s<=w;s++){
    if(a[start+s]!==v&&a[start+s]!==v+1)throw Error('unexpected value');
    if(a[start+s]===v+1)n++;
    if(BigInt(n)!==rank(k,BigInt(s)))throw Error('mismatch '+k+' '+s);
    checked++;
  }
  console.log('direct k='+k+' v='+v+' W='+w+' high='+n);
}
console.log('direct_rank_queries='+checked);
function asBigFraction(x,y,scale=1000000000000n){
  return ((x*scale)/y).toString().padStart(12,'0');
}
for(let k of [7,8,12,16,25,50,100,250,500,550]){
  let j=k,p=1n;
  while(j>2){const nv=1n<<BigInt(j);if(p*nv>W[k])break;p*=nv;j--;}
  const h=rank(k,W[k]), x=W[k]/p, xfrac=asBigFraction(W[k]%p,p);
  const d=BigInt(k-j);
  // Scaled ratio H/W * (3/2)^(k-j), floor at 12 fractional digits.
  const sc=(h*3n**d*1000000000000n)/(W[k]*2n**d);
  const ds=sc.toString().padStart(13,'0');
  console.log('compressed k='+k+' j='+j+' x='+x+'.'+xfrac+
    ' H_bits='+h.toString(2).length+' W_bits='+W[k].toString(2).length+
    ' normalized_density='+ds.slice(0,-12)+'.'+ds.slice(-12));
}
console.log('COMPRESSED_RANK_REPLAY_EXIT0');
