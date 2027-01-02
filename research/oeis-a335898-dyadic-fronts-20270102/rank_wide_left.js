#!/usr/bin/env node
'use strict';
// Exact rank of 2^k-1 in the safe suffix. All large offsets are BigInt.
const K=550,D=[0n,0n,13n,111n],E=[0n,0n,0n,112n],L=[0n,0n,0n,10n];
for(let k=4;k<=K;k++){
 const v=1n<<BigInt(k), w=D[k-1]+1n;
 E[k]=v*w; D[k]=E[k]+BigInt(k%2); L[k]=w-2n*v-4n;
}
const M=Array.from({length:K+1},()=>new Map());
const ceil3=x=>(x+2n)/3n;
function previous(k,j){
 const r=rank(k-1,j);
 return [r,rank(k-1,j+1n)-r];
}
function hback(k,t){
 const v=1n<<BigInt(k),q=t/v,r=t%v, [c,b]=previous(k,q);
 const phase=(c%2n? v:2n*v)-1n-r;
 return b===1n&&phase%3n===0n ? 1n:0n;
}
function rank(k,s){
 if(s<0n||s>L[k])throw Error('domain '+k);
 if(s===0n)return 0n;
 if(k===3)return s-s/3n;
 if(M[k].has(s))return M[k].get(s);
 const v=1n<<BigInt(k),q=s/v,r=s%v;
 const c=rank(k-1,q), b=r===0n?0n:rank(k-1,q+1n)-c;
 const lastPart=v*(c%2n)+r*b;
 const full=ceil3(2n*v);
 const a=(c/2n)*full+full-ceil3(2n*v-lastPart);
 const out=2n*a+(k%2===0?hback(k,s):-hback(k,s-1n));
 if(out<0n||out>s)throw Error('rank range '+k+' '+s);
 M[k].set(s,out);return out;
}
const N=Number(D[6]),a=new Uint8Array(N+1);
a[1]=a[2]=1;
for(let i=3,x=1,y=1;i<=N;i++){
 let z=x+y;a[i]=z;x=y;y=a[Math.floor(i/z)];
}
let total=0;
for(let k=3;k<=6;k++){
 let c=0,s=Number(L[k]),d=Number(D[k]),v=2**k;
 for(let j=0;j<=s;j++){
  if(j>0&&a[d-j+1]===v-1)c++;
  if(rank(k,BigInt(j))!==BigInt(c))throw Error('direct mismatch '+k+' '+j);
  total++;
 }
 console.log('direct k='+k+' safe='+s+' low='+c);
}
console.log('all_direct_ranks='+total);
for(let k of [7,8,16,50,100,250,500,550]){
 const r=rank(k,L[k]),m=L[k]/2n,q=rank(k,m);
 console.log('compressed k='+k+' safe_bits='+L[k].toString(2).length+
   ' low_bits='+r.toString(2).length+' half_rank_last9='+q.toString().slice(-9));
}
console.log('EXACT_BACKWARD_RANK_EXIT0');
