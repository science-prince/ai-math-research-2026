'use strict';
const {createHash}=require('node:crypto');
const gcd=(a,b)=>{while(b){let r=a%b;a=b;b=r}return a};
const odd=(a)=>{while(a%2===0)a/=2;return a};
function pc(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24}
const low=(n)=>n===32?0xffffffff:(2**n-1);
const has=(A,t)=> (A[Math.floor(t/32)]>>>(t&31))&1;
function repeatWord(A,m,x){
  if(m>=32&&x+32<=m){
    const q=Math.floor(x/32), r=x&31;
    return r ? (A[q]>>>r)|(A[q+1]<<(32-r)): A[q] | 0;
  }
  let z=0;
  for(let j=0;j<32;j++){
    z|=has(A,x)<<j;
    if(++x===m)x=0;
  }
  return z;
}
function maskSet(m) {
  const hs=[], masks=[];
  for(let h=0;h<(m+1)/2;h++) {
    if(m%(2*h+1)!==0)continue;
    const mask=new Int32Array(m);
    for(let phase=0;phase<m;phase++){
      let u=0;
      for(let b=0;b<32;b++){
        let t=phase*32+b-h+m;
        if(gcd(m,(2*t+1)%m)===2*h+1)u|=1<<b;
      }
      mask[phase]=u;
    }
    hs.push(h);masks.push(mask);
  }
  return {hs,masks};
}
function packed(A,M,m) {
  const newM=M/gcd(M,m)*m, len=Math.ceil(newM/32), B=new Uint32Array(len);
  const {hs,masks}=maskSet(m);
  let x=0,phase=0,prev=repeatWord(A,M,((M-32)%M+M)%M),prev2=repeatWord(A,M,((M-64)%M+M)%M),card=0;
  const n=hs.length;
  for(let j=0;j<len;j++){
    const now=repeatWord(A,M,x);
    let v=now&masks[0][phase];
    for(let d=1;d<n;d++) {
      const h=hs[d];
      const shifted=h<32?((now<<h)|(prev>>>(32-h))):h===32?prev:((prev<<(h-32))|(prev2>>>(64-h)));
      v|=shifted&masks[d][phase];
    }
    if(j===len-1)v&=low(newM-32*j);
    B[j]=v;card+=pc(v);prev2=prev;prev=now;
    x+=32;if(x>=M)x%=M;
    if(++phase===m)phase=0;
  }
  return [B,newM,card];
}
function sparseForward(A,M,m) {
  const newM=M/gcd(M,m)*m, len=Math.ceil(newM/32), B=new Uint32Array(len);
  const steps=Array.from({length:m},(_,t)=>(gcd(2*t+1,m)-1)/2);
  let x=0,r=0;
  for(let t=0;t<newM;t++){
    if(has(A,x)){
      let z=t+steps[r];if(z>=newM)z-=newM;
      B[Math.floor(z/32)]|=1<<(z&31);
    }
    if(++x===M)x=0;
    if(++r===m)r=0;
  }
  let card=0;
  for(const v of B)card+=pc(v);
  return [B,newM,card];
}
function stableHash(A){
  const h=createHash('sha256');
  let b=Buffer.from(A.buffer,A.byteOffset,A.byteLength);
  for(let i=0;i<b.length;i+=1048576)h.update(b.subarray(i,i+1048576));
  return h.digest('hex');
}
function popA(A) {let c=0;for(const v of A)c+=pc(v);return c;}
function mod(v,M){return ((v%M)+M)%M;}
function pairCount(A,M,h){
  let c=0,x=mod(-h,M);
  for(let j=0;j<A.length;j++){
    c+=pc(A[j]&repeatWord(A,M,x));
    x+=32;if(x>=M)x%=M;
  }
  return c;
}
function stage30(A,M, audit=null){
  // S31not: after F29, q29-slices are S except missing q=14 and enhanced q=28.
  // F30=F15 needs h=0,1,2,7; differences <14, so singleton base-missing slot can't be filled by any enhancement.
  const m=15,{hs,masks}=maskSet(m),R=29,S=14;let phase=0;
  let unique=0, union=0, extra=0, parity=0;
  const off=Array(2*hs.length);
  for(let d=0;d<hs.length;d++){off[d]=mod(-hs[d],M);off[d+hs.length]=mod(-hs[d]-S,M);}
  for(let j=0;j<A.length;j++){
    let hit=0, two=0; const B=[0,0,0,0],E=[0,0,0,0];
    for(let d=0;d<hs.length;d++){
      B[d]=repeatWord(A,M,off[d])&masks[d][phase];
      E[d]=repeatWord(A,M,off[d+hs.length])&masks[d][phase];
      two|=hit&B[d];hit|=B[d];
    }
    let clip=j===A.length-1?low(M-32*j):-1;
    unique+=pc(hit&~two&clip);
    union+=pc(hit&clip);
    for(let d=0;d<hs.length;d++)extra+=pc(E[d]&~hit&clip);
    if(audit&&j%7919===0) audit(j, hs, B, E, clip);
    for(let d=0;d<off.length;d++){off[d]+=32;if(off[d]>=M)off[d]%=M;}
    if(++phase===m)phase=0;
  }
  return [R*union-unique+extra,unique,union,extra];
}
const useSlow=process.argv.includes('--slow'), max=process.argv.includes('--short')?23:28;
let A=new Uint32Array(1);A[0]=1;let M=1,C=1;
for(let k=3;k<=max;k++){
 let m=odd(k);
 if(m!==1) [A,M,C]=(useSlow?sparseForward:packed)(A,M,m);
 console.log(JSON.stringify({k,M,C,density:C/M,sha:stableHash(A)}));
}
if(max<28)process.exit();
const pairs=pairCount(A,M,14);
console.log(JSON.stringify({k:29,M:29*M,C:29*C-pairs,pairs,density:(29*C-pairs)/(29*M)}));
const [next,unique,union,extra]=stage30(A,M);
console.log(JSON.stringify({k:30,M:29*M,C:next,unique,union,extra,density:next/(29*M)}));
function corr31(A,M){
  const m=15,{hs,masks}=maskSet(m),w=hs.length,delta=15,p=29;
  const offset=new Array(4*w);
  const B = new Int32Array(2*w),E=new Int32Array(2*w);
  for(let side=0;side<2;side++)for(let d=0;d<w;d++){
    offset[2*w*side+d]=mod(-hs[d]-side*delta,M);
    offset[2*w*side+w+d]=mod(-hs[d]-side*delta-14,M);
  }
  let c=0;
  for(let j=0,phase=0;j<A.length;j++){
    const prevPhase=(phase+15-delta)%15;
    let hit=0,two=0,hit1=0,two1=0;
    for(let d=0;d<w;d++){
      B[d]=repeatWord(A,M,offset[d])&masks[d][phase];
      B[w+d]=repeatWord(A,M,offset[2*w+d])&masks[d][prevPhase];
      E[d]=repeatWord(A,M,offset[w+d])&masks[d][phase];
      E[w+d]=repeatWord(A,M,offset[3*w+d])&masks[d][prevPhase];
      two|=hit&B[d];hit|=B[d];
      two1|=hit1&B[w+d];hit1|=B[w+d];
    }
    let clip=j===A.length-1?low(M-32*j):-1;
    c+=p*pc(hit&hit1&clip)-pc(hit&~two&hit1&clip)-pc(hit1&~two1&hit&clip);
    for(let d=0;d<w;d++){
      E[d]&=~hit;E[w+d]&=~hit1;
      B[d]&=~two;B[w+d]&=~two1;
      c+=pc(E[d]&hit1&clip)+pc(E[w+d]&hit&clip)-pc(E[w+d]&B[d]&clip);
    }
    c-=pc(E[1]&B[w]&clip)+pc(E[2]&B[w+1]&clip);
    for(let d=0;d<offset.length;d++){offset[d]+=32;if(offset[d]>=M)offset[d]%=M;}
    if(++phase===m)phase=0;
  }
  return c;
}
const c31=corr31(A,M);
console.log(JSON.stringify({k:31,M:31*29*M,C:31*next-c31,pairs:c31,density:(31*next-c31)/(31*29*M)}));

function factors(n){const out=[];for(let p=2;p<=n;p++)if(n%p===0){out.push(p);while(n%p===0)n/=p;}return out;}
function shadow(A,M,P,U,H,T, pushF, pairF){
 const out=[];
 for(let k=32;k<=90;k++){
   const e=odd(k),d=gcd(e,M),fac=factors(e),lift=e/gcd(e,Number(P%BigInt(e))),old=P/BigInt(M);
   P*=BigInt(lift);
   U*=BigInt(lift);
   const F=P/BigInt(M);
   let occ=BigInt(lift)*H,loss=0n;
   if(lift===e && e>1 && fac.length===1 && fac[0]===e) {
     // Independent prime in the period. Compare two old fibers translated by h.
     const coeff=2n*H-old;
     if(coeff>0n)loss=coeff*BigInt(pairF(A,M,(e-1)/2));
     occ=BigInt(e-1)*H;
   } else {
     if(lift>1&&fac.length===1&&lift===fac[0]&&d===e/lift)occ=BigInt(lift-1)*H;
     else if(e!==d)for(const p of fac){
       let f=e/p;while(f%p===0)f/=p;
       if(d% (e/f)!==0)occ-=F/BigInt(p);
     }
     if(2n*occ<=F)break;
     if(d>1){
       let [B,period,newT]=pushF(A,M,d);
       if(period!==M||T<newT)throw Error('base not preserved');
       loss=(2n*occ-F)*BigInt(T-newT);
       A=B;T=newT;
     }
   }
   H=occ;U-=loss;
   out.push({k,d,lift,T,P:P.toString(),U:U.toString(),H:H.toString(),loss:loss.toString(),upper:Number(U)/Number(P),cover:Number(H)/Number(F)});
   console.log(JSON.stringify(out.at(-1)));
 }
 return out;
}
const [s30,m30,b30] = packed(A,M,15);
if(m30!==M || b30!==union)throw Error('base independent mismatch');
shadow(s30,M,31n*29n*BigInt(M),31n*BigInt(next)-BigInt(c31),840n,b30,packed,pairCount);
