'use strict';
function C(n,k){let z=1;for(let i=1;i<=k;i++)z=z*(n-i+1)/i;return Math.round(z)}
let seed=0x918d17c5;
const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
for(let d=0;d<=9;d++){
 const N=1<<d,M=3**d,pc=new Uint8Array(N),pv=Array.from({length:d},(_,i)=>3**i);
 for(let x=1;x<N;x++)pc[x]=pc[x>>1]+(x&1);
 const F=new Uint8Array(N),ball=Array.from(F.keys()).filter(x=>pc[x]<=2);
 const l=new Uint16Array(M),u=new Uint16Array(M),first=new Int16Array(M).fill(-1),second=new Int16Array(M),PS=[];
 const on=new Uint8Array(M);
 for(let face=0;face<M;face++){
  let x=face,p=[];
  for(let j=0;j<d;j++,x=(x/3)|0){
   const a=x%3;
   if(a!==1)u[face]|=1<<j;
   if(a===2)l[face]|=1<<j;
   if(a) p.push(face-a*pv[j]);
   else if(first[face]<0){first[face]=face+pv[j];second[face]=face+2*pv[j];}
  }
  PS.push(p);
 }
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const den=Array.from({length:d+1},(_,k)=>C(d+k,k));
 const S=den.reduce((a,b)=>a/gcd(a,b)*b,1);
 if(!Number.isSafeInteger(S*N*N))throw Error('overflow');
 const weights=den.map(a=>S/a);
 const exact=d<=5,cases=exact?2**ball.length:6500;
 let maxP=0,maxZ=0,maxSum=0,checkP=0,checkZ=0;
 for(let it=0;it<cases;it++){
  F.fill(1);
  if(exact){for(let i=0;i<ball.length;i++)if(it>>>i&1)F[ball[i]]=0;}
  else if(it%2){const theta=1+rand()%99;for(const x of ball)if(rand()%100<theta)F[x]=0;}
  else {let k=1+rand()%Math.min(ball.length,3*d);while(k--)F[ball[rand()%ball.length]]=0;}
  let bad=0,e=0,h=0,k=0;
  for(const x of ball)if(!F[x]){bad|=x;h++;if(pc[x]===2)e++;}
  for(let i=0;i<d;i++)if((bad>>i&1)&&F[1<<i])k++;
  const b=pc[bad];let tris=0;
  for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)if(!F[(1<<i)|(1<<j)])
   for(let r=j+1;r<d;r++)if(!F[(1<<i)|(1<<r)]&&!F[(1<<j)|(1<<r)])tris++;
  for(let q=M-1;q>=0;q--)on[q]=first[q]<0?F[l[q]]:on[first[q]]&on[second[q]];
  let P=0,Z=0;
  for(let q=0;q<M;q++)if(on[q]&&!PS[q].some(a=>on[a])){
   const w=weights[d-pc[u[q]^l[q]]];
   if(l[q])P+=w;else Z+=w;
  }
  if(h>0&&b>=1){
   checkP++;
   if(P*(d+1)>S*(d-1))throw Error('positive budget');
   if((k-e-b+1)*(d+3)+3*tris>0)throw Error('graph arithmetic');
  }
  if(h>0&&F[0]){checkZ++;if(Z*(d+1)>2*S)throw Error('zero side cover')}
  if(!F[0]&&Z)throw Error('origin should block zero');
  if(P+Z>S)throw Error('whole budget');
  maxP=Math.max(maxP,P);maxZ=Math.max(maxZ,Z);maxSum=Math.max(maxSum,P+Z);
 }
 console.log(JSON.stringify({d,ball:ball.length,exact,cases,checkP,checkZ,scale:S,maxP,maxZ,maxSum}));
}