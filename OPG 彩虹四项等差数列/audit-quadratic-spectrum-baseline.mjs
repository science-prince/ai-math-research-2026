"use strict"; // Integer spectral certificates for selected odd primes, no transcendental floating calls
const ck=(x,s)=>{if(!x)throw Error(s);};
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const F=(a,b)=>{const g=gcd(a,b);return [a/g,b/g];};
const plus=([a,b],[c,d])=>F(a*d+b*c,b*d), times=([a,b],m)=>F(a*m,b), neg=([a,b])=>[-a,b];
const lt=([a,b],[c,d])=>a*d<c*b;
function at(q,N){
 const Q=BigInt(q),m=seq(N).reduce((s,j)=>plus(s,[j%2?-1n:1n,BigInt(2*j+1)*Q**BigInt(2*j+1)]),[0n,1n]);
 const z=plus(m,[N%2?-1n:1n,BigInt(2*N+1)*Q**BigInt(2*N+1)]);
 return N%2?[m,z]:[z,m];
}
const seq=n=>Array.from({length:n},(_,i)=>i), a5=at(5,16),a239=at(239,6);
const PL=plus(times(a5[0],16n),times(a239[1],-4n)),PH=plus(times(a5[1],16n),times(a239[0],-4n));
const pLo=3141592653589793238n,pHi=3141592653589793239n,Pden=10n**18n;
ck(lt([pLo,Pden],PL)&&lt(PH,[pHi,Pden]),"verified decimal pi interval via Machin alternating sums");
const scale=1n<<24n,SCALE=Number(scale);
const fac=[1n];for(let k=1;k<=16;k++)fac.push(fac.at(-1)*BigInt(k));
function cosBounds(h){
 const U=new Int32Array(h),L=new Int32Array(h),D=BigInt(h)*Pden;
 function poly(q,b,par){ // par=false lower with degree 14; par=true upper with degree16
   let s=0n;const A=BigInt(q)*b;
   for(let j=0;j<=(par?8:7);j++){
      const k=2*j,b=D**BigInt(k)*fac[k],a=scale*A**BigInt(k),flo=a/b,cei=(a+b-1n)/b;
      s+=j%2?-(par?flo:cei):(par?cei:flo);
   }
   return s;
 }
 for(let k=0;k<=Math.floor(h/2);k++){
   const t=4*k<=h?2*k:h-2*k;
   let lo=poly(t,pHi,false),hi=poly(t,pLo,true);
   if(4*k>h)[lo,hi]=[-hi,-lo];
   ck(lo<=hi&&hi-lo<=17n,"Taylor interval precision");
   L[k]=L[(h-k)%h]=Number(lo);U[k]=U[(h-k)%h]=Number(hi);
 }
 return {L,U};
}
function data(p){
 const h=(p-1)/2,chi=new Int8Array(p).fill(-1),mod=x=>((x%p)+p)%p;chi[0]=0;
 for(let x=1;x<p;x++)chi[mod(x*x)]=1;
 let g=null,H=null;
 for(let u=2;u<p;u++)if(chi[u]===1){
   let x=1,a=[];do{a.push(x);x=mod(x*u);}while(x!==1);
   if(a.length===h){g=u;H=a;break;}
 }
 ck(g&&H,"square generator");
 let T=0;
 for(let x=0;x<p;x++){
   const s=seq(7).map(j=>chi[(x+j)%p]);
   if(s.every(v=>v!==0)&&s[0]===s[4]&&s[1]===s[5]&&s[2]===s[6]&&s[0]===-s[2]&&s[1]===-s[3])T++;
 }
 const inv=seq(4).map((_,x)=>x===0?0:(()=>{let j=1;while(mod(x*j)!==1)j++;return j;})());
 const K=H.map(x=>{
   if(x===1)return 0;
   let k=0;
   for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
     const [a,b]=seq(4).filter(x=>x!==i&&x!==j);
     if(chi[mod(((j-a)+(a-i)*x)*inv[j-i])]===-1&&chi[mod(((j-b)+(b-i)*x)*inv[j-i])]===-1)k++;
   }
   return k;
 });
 ck(K.every((x,i)=>x===K[(h-i)%h]),"K symmetric over square group");
 return {h,g,K,T};
}
const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;};
const tests=[];
for(const p of [421,509,601,701,809,997,1201,1601,2003,3001,4001,5003,6007,8009,10007,15013,20011]){
 ck(prime(p),"prime test input");const st=Date.now();
 const {h,g,K,T}=data(p),{U,L}=cosBounds(h);
 let hi=0,lo=0,best=0;
 for(let i=1;i<h;i++){
   let v=0,w=0,k=0;
   for(let j=0;j<h;j++){
      v+=K[j]*U[k];w+=K[j]*L[k];
      k+=i;if(k>=h)k-=h;
   }
   if(v>hi){hi=v;best=i;}lo=Math.max(lo,w);
 }
 const gap=BigInt(p-1)*(2n*scale*BigInt(T)-5n*BigInt(hi))-120n*scale;
 tests.push({p,h,g,T,modes:h-1,scale:SCALE,lambdaLoNumer:lo,lambdaHiNumer:hi,modeOfBound:best,gap:String(gap),proved:gap>0n,ms:Date.now()-st});
}
console.log(JSON.stringify(tests));
