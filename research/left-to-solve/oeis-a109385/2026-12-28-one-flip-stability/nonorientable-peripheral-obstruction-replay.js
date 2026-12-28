"use strict";
const Nmax=252;
const choose=Array.from({length:Nmax+1},(_,n)=>Array(n+1).fill(0n));
choose[0][0]=1n;
for(let n=1;n<=Nmax;n++)for(let k=0;k<=n;k++)choose[n][k]=(choose[n-1][k]??0n)+(k?choose[n-1][k-1]:0n);
function weight(n,a,b){return choose[n][b]*choose[b][a];}
function exactProfile(n){
 const m=n/3, u=new Uint8Array(n+1);
 for(let k=m;k<=2*m;k++)u[k]=1;
 for(let k=m-2;k>=0;){
  const a=Math.ceil(k/2);for(let i=a;i<=k;i++){u[i]=1;u[n-i]=1;}
  k=a-2;
 }
 return u;
}
function maxSym(n){
 const dp=[];
 for(let b=0;b<=n;b++){
  let best=dp[b-1]??0n;
  for(let a=0;a<=b;a++){
   const v=weight(n,a,b)+(dp[a-2]??0n);
   if(v>best)best=v;
  }
  dp.push(best);
 }
 return dp[n];
}
const bit=i=>1n<<BigInt(i);
function pop(z){let k=0;while(z){z&=z-1n;k++;}return k;}
function chosen(n,k,excluded){let x=0n;for(let i=0;i<n && k;i++)if(!(excluded&bit(i))){x|=bit(i);k--;}if(k)throw Error("no witness");return x;}
let dimensions=0,sumPos=0,sumNeg=0,sumBinate=0;
for(let n=18;n<=Nmax;n+=3){
 const m=n/3,t=m-3,profile=exactProfile(n);
 let exact=0n;
 for(let k=0;k<=n;k++)if(profile[k]){
  let b=k;while(b+1<=n&&profile[b+1])b++;
  exact+=weight(n,k,b);k=b;
 }
 if(exact!==maxSym(n))throw Error("profile failed");
 if(!(profile[t-1]&&profile[t]&&profile[t+1]&&!profile[m-1]&&!profile[2*m+1]))throw Error("bad layers");
 const core=chosen(n,t-2,0n), extra=[];
 for(let i=0;i<n&&extra.length<6;i++)if(!(core&bit(i)))extra.push(i);
 const holes=Array.from({length:3},(_,i)=>core|bit(extra[2*i])|bit(extra[2*i+1]));
 const f=x=>!!profile[pop(x)]&&!holes.includes(x);
 for(let i=0;i<3;i++)for(let j=0;j<i;j++)if(pop(holes[i]^holes[j])!==4)throw Error("bad deletion spacing");
 if(choose[n][t]<=6n)throw Error("bad rank t distance");
 for(let i=0;i<n;i++){
  const I=bit(i), up=chosen(n,m-1,I), down=chosen(n,2*m,I);
  if(f(up)||!f(up|I)||!f(down)||f(down|I))throw Error("binate witness failed");
  sumBinate++;
  for(let j=i+1;j<n;j++){
   const J=bit(j), b=chosen(n,m-1,I|J);
   if(f(b)||!f(b|I)||!f(b|J)||!f(b|I|J))throw Error("equal constraint square failed");
   sumPos++;
  }
 }
 const x=holes[0];
 for(let i=0;i<n;i++)if(x&bit(i))for(let j=0;j<n;j++)if(!(x&bit(j))){
  const I=bit(i), J=bit(j), base=x^I;
  if(!f(base)||f(x)||!f(base|J)||!f(x|J))throw Error("opposite constraint square failed");
  sumNeg++;
 }
 dimensions++;
 if(n===18||n===Nmax)console.log("BOUNDARY_DIM",n,"T",t,"SYMMETRIC_OPT_EXACT",exact.toString(),"CENTRAL_EXACT",weight(n,m,2*m).toString());
}
console.log("DIMS",dimensions,"SUM_EQUAL_SQUARES",sumPos,"SUM_OPPOSITE_SQUARES",sumNeg,"SUM_BINATE_COORD_WITNESSES",sumBinate);
