'use strict';
const A=require('node:assert/strict');
const fs=[1n];for(let i=1;i<=256;i++)fs.push(fs[i-1]*BigInt(i));
const C=(n,k)=>k<0||k>n?0n:fs[n]/(fs[k]*fs[n-k]);
const W=(n,l,h)=>C(n,l)*C(n-l,h-l);
const B=(n,k)=>k<0?0n:C(n,k)*C(k,k>>1)+B(n,Math.ceil(k/2)-2);
function literal(n,a,b,bit){
 const N=1<<n,F=N-1,sz=new Uint8Array(N),p3=new Uint32Array(N),T=new Uint8Array(N),
    checked=new Uint8Array(3**n),ok=new Uint8Array(3**n);
 for(let x=0;x<N;x++){
  if(x){sz[x]=sz[x&(x-1)]+1;p3[x]=p3[x&(x-1)]+3**(31-Math.clz32(x&-x));}
  const t=sz[x];
  T[x]=t===a-1||t===b+1||(t>a&&t<b)||(t===a&&!(x&bit))||(t===b&&Boolean(x&bit))?1:0;
 }
 function good(p,d){
  const id=p3[p]+2*p3[d];if(checked[id])return ok[id];
  checked[id]=1;
  if(!d)return ok[id]=T[p];
  const k=d&-d;
  return ok[id]=good(p,d^k)&&good(p|k,d^k);
 }
 const out=[0,0,0];
 for(let p=0;p<N;p++)for(let d=F^p;;d=(d-1)&(F^p)){
   if(good(p,d)){
    let maximal=true;
    for(let z=p;z;z&=z-1){const k=z&-z;if(good(p^k,d|k)){maximal=false;break;}}
    if(maximal)for(let z=F^(p|d);z;z&=z-1)if(good(p,d|(z&-z))){maximal=false;break;}
    if(maximal)out[d&bit?2:p&bit?1:0]++;
   }
   if(!d)break;
 }
 for(let y=0;y<N;y++){
  const t=sz[y], expected=(a<=t&&t<=b)||(t===a-2&&!(y&bit))||(t===b+2&&Boolean(y&bit));
  A.equal(Boolean(T[y^bit]),expected);
 }
 return out.map(BigInt);
}
let cases=0,strict=0,excess=0,eq=0;
for(let n=3;n<=256;n++){
 const w=Math.floor(n/3),a0=Math.floor((n+1)/3),c0=Math.floor((n+2)/3);
 for(const a of new Set([a0,c0])){
  const b=a+w,c=n-b;
  const u=W(n-1,a-1,b-1)+C(n-1,c-2);
  const v=W(n-1,a,b)+C(n-1,a-2);
  const s=W(n-1,a,b-1),q=u+v+s;
  A.equal(q,W(n,a,b)+C(n-1,a-2)+C(n-1,c-2));
  const h=W(n,a,b)+B(n,a-2)+B(n,c-2);
  A.equal(q===h,n<=6);
  A.equal(q>W(n,a,b),n>=4);
  strict+=Number(q<h);eq+=Number(q===h);excess+=Number(q>W(n,a,b));
  if(n<=11){
   for(let i=0;i<n;i++){A.deepEqual(literal(n,a,b,1<<i),[u,v,s]);cases++;}
   console.log('n='+n+' left='+a+' right='+c+' cofactor0='+u+' cofactor1='+v+
      ' free='+s+' total='+q+' central='+W(n,a,b)+' symmetric='+h);
  }
 }
}
console.log('TOTAL literalCoordinateCases='+cases+' aboveCentral='+excess+' equalSymmetric='+eq+
   ' belowSymmetric='+strict+' violations=0');
