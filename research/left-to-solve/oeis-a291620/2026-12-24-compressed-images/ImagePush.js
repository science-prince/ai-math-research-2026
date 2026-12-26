'use strict';
const {createHash}=require('node:crypto');
const MOD=(x,m)=>((x%m)+m)%m;
function common(a,b){if(!b)return a;return common(b,a%b)}
const pop8=Uint8Array.from(Array(256).keys(),x=>x.toString(2).replaceAll('0','').length);
function count(x){return pop8[x&255]+pop8[(x>>>8)&255]+pop8[(x>>>16)&255]+pop8[x>>>24]}
function clip(i){return i===0?0:i===32?-1:(-1>>>(32-i))}
function window(A,pos,m){
 if(m<32){let c=0;for(let j=0;j<32;j++)c|=((A[0]>>>(MOD(pos+j,m)))&1)<<j;return c;}
 let q=Math.floor(pos/32), r=pos&31, u=A[q]>>>r;
 if(r)u|=A[q+1]<<(32-r);
 const n=m-pos;
 return n<32?(u&clip(n))|(A[0]<<n):u;
}
function transitions(m, incoming) {
 const d=Array.from({length:m},(_,r)=>common(2*r+1,m)).filter((v,i,a)=>a.indexOf(v)===i).sort((a,b)=>a-b);
 const h=d.map(x=>(x-1)/2), masks=h.map(()=>new Int32Array(m));
 // Push masks use source positions; for the CRT final pair, reverse each exact shift.
 for(let off=0;off<m;off++)for(let bit=0;bit<32;bit++){
   if(!incoming){
     const v=d.indexOf(common(2*(32*off+bit)+1,m));
     masks[v][off]|=1<<bit;
   } else for(let t=0;t<h.length;t++){
     const x=32*off+bit-h[t]+m;
     if(common(2*x+1,m)===d[t])masks[t][off]|=1<<bit;
   }
 }
 return {h,masks};
}
function push(A,m,e){
 const L=m/common(m,e)*e,W=Math.ceil(L/32);
 const B=new Uint32Array(W+2),{h,masks}=transitions(e,false);
 let a=0,off=0;
 for(let j=0;j<W;j++){
   let v=window(A,a,m);
   if(j===W-1)v&=clip(L-32*j);
   B[j]|=v&masks[0][off];
   for(let d=1;d<h.length;d++){
     const g=v&masks[d][off],s=h[d]&31,z=j+(h[d]>>>5);
     B[z]|=g<<s;
     if(s)B[z+1]|=g>>>(32-s);
   }
   a+=32;if(a>=m)a%=m;
   if(++off===e)off=0;
 }
 const n=L-32*(W-1);
 B[0]|=(B[W-1]>>>n)|(B[W]<<(32-n));
 B[1]|=(B[W]>>>n)|(B[W+1]<<(32-n));
 B[W-1]&=clip(n);
 return [B.subarray(0,W),L];
}
function correlation(A,m,d){
 const n=A.length; let x=MOD(-d,m),s=0;
 for(let j=0;j<n;j++){
   s+=count(A[j]&window(A,x,m));
   x+=32;if(x>=m)x%=m;
 }
 return s;
}
function compressed(A,M){
 // Explicit slice oracles. At 29 only slice 14 is deleted and 28 expanded;
 // at 30 read one of them after each shift. At other slice coordinates the
 // 30th output equals its base, allowing a common baseline for 29 terms.
 const {h,masks}=transitions(15,true),W=h.length, d=15;
 const raw=[new Int32Array(W),new Int32Array(W)],plus=[new Int32Array(W),new Int32Array(W)];
 const off=[new Array(2*W),new Array(2*W)];
 for(let side=0;side<2;side++)for(let j=0;j<W;j++){
   off[side][j]=MOD(-h[j]-side*d,M);
   off[side][j+W]=MOD(-h[j]-side*d-14,M);
 }
 const exc0=[...new Set(h.flatMap(t=>[MOD(14+t,29),MOD(28+t,29)]))];
 const exc=[...new Set([...exc0,...exc0.map(q=>MOD(q+d,29))])];
 // Independently derive the full list of symbolic slice selectors, without using
 // a disjointness identity. q and q-d are indexed modulo 29.
 const selectors=[[],[]];
 for(let side=0;side<2;side++)for(const q of exc){
   selectors[side].push(h.map(t=> {
     const p=MOD(q-side*d-t,29);
     return p===14?0:p===28?2:1;
   }));
 }
 let total=0,corr=0,phase=0;
 for(let i=0;i<A.length;i++){
   const keep=i===A.length-1?clip(M-32*i):-1;
   let base=0,base1=0;
   for(let j=0;j<W;j++){
     const m0=masks[j][phase],m1=masks[j][MOD(phase-d,15)];
     raw[0][j]=window(A,off[0][j],M)&m0;
     raw[1][j]=window(A,off[1][j],M)&m1;
     plus[0][j]=window(A,off[0][j+W],M)&m0;
     plus[1][j]=window(A,off[1][j+W],M)&m1;
     base|=raw[0][j];base1|=raw[1][j];
   }
   total+=(29-exc.length)*count(base&keep);
   corr+=(29-exc.length)*count(base&base1&keep);
   for(let r=0;r<exc.length;r++){
     let x=0,y=0;const a=selectors[0][r],b=selectors[1][r];
     for(let j=0;j<W;j++){
       if(a[j])x|=raw[0][j];
       if(a[j]===2)x|=plus[0][j];
       if(b[j])y|=raw[1][j];
       if(b[j]===2)y|=plus[1][j];
     }
     total+=count(x&keep);corr+=count(x&y&keep);
   }
   for(let side=0;side<2;side++)for(let j=0;j<2*W;j++){
     off[side][j]+=32;
     if(off[side][j]>=M)off[side][j]%=M;
   }
   if(++phase===15)phase=0;
 }
 return [total,corr];
}
let A=Uint32Array.of(1),M=1,C=1;
for(let n=3;n<=28;n++){
 let e=n;while(!(e&1))e/=2;
 if(e!==1)[A,M]=push(A,M,e);
 C=0;for(let i=0;i<A.length;i++)C+=count(A[i]);
 const sha=createHash('sha256').update(Buffer.from(A.buffer,A.byteOffset,A.byteLength)).digest('hex');
 console.log(JSON.stringify({k:n,M,C,sha}));
}
const x29=correlation(A,M,14);
console.log(JSON.stringify({k:29,M:29*M,C:29*C-x29,pairs:x29}));
const [C30,x31]=compressed(A,M);
console.log(JSON.stringify({k:30,M:29*M,C:C30}));
console.log(JSON.stringify({k:31,M:31*29*M,C:31*C30-x31,pairs:x31}));

function factors(n){const out=[];for(let p=2;p<=n;p++)if(n%p===0){out.push(p);while(n%p===0)n/=p;}return out;}
const gcd=common;
const odd=(n)=>{while(n%2===0)n/=2;return n;};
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

function stepPush(A,M,d){
  const [B,P]=push(A,M,d);
  let C=0; for(let z=0;z<B.length;z++)C+=count(B[z]);
  return [B,P,C];
}
const [base,s30,b30]=stepPush(A,M,15);
if(s30!==M)throw Error('base period unexpectedly changes');
shadow(base,M,31n*29n*BigInt(M),31n*BigInt(C30)-BigInt(x31),840n,b30,stepPush,correlation);
