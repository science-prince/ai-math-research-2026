// Exact audit for the MO 385398 shear-parameter coefficients.
// Run with Node.js. No libraries or floating point.
"use strict";
const as=(b,s)=>{if(!b)throw Error(s);};
const f=n=>{let a=1n;for(let k=2;k<=n;k++)a*=BigInt(k);return a;};
const b=(n,j)=>j<0||j>n?0n:f(n)/f(j)/f(n-j);
const sg=n=>n%2?-1n:1n;
const asArray=(a,M)=>Array.from({length:M+1},(_,i)=>a[i]??0n);
function transfer(n,J){
 const N=1<<n, all=N-1, sums=Array(N).fill(0), parity=Array(N).fill(0),
   choose=Array.from({length:n},(_,a)=>Array.from({length:n},(_,j)=>b(a,j)));
 for(let m=1;m<N;m++){const s=m&-m,u=31-Math.clz32(s);sums[m]=sums[m^s]+u;parity[m]=parity[m^s]^1;}
 let states=new Map([[0,[1n]]]), peaks=1;
 for(let i=0;i<n;i++){
   const next=new Map();
   for(const [key,x] of states){
     const P=Math.floor(key/N), Q=key&(N-1), k=sums[Q]-sums[P];
     for(let p=0;p<n;p++){
       if(P>>p&1||p<k)continue;
       const z=sg(k+parity[P>>(p+1)])*choose[p][k], np=P|(1<<p);
       for(let q=0;q<n;q++){
         const h=k+q-p;
         if(Q>>q&1||h<0||h>n-1||h>J)continue;
         const nq=Q|(1<<q), ix=np*N+nq, a=z*sg(parity[Q>>(q+1)]);
         for(let j=0;j<x.length&&j+k<=J;j++)if(x[j]){
            let y=next.get(ix);
            if(!y)next.set(ix,y=[]);
            y[j+k]=(y[j+k]??0n)+a*x[j];
         }
       }
     }
   }
   if(next.size>peaks)peaks=next.size;
   states=next;
 }
 return [asArray(states.get(all*N+all),J),peaks];
}
// Second evaluator: signed Vandermonde products at a=1,...,n.
// Every factor is affine in t; recover all coefficients before dividing by Vandermonde(a).
function direct(n){
 const M=n*(n-1)/2, a=Array(n).fill(0), sum=Array(M+1).fill(0n);
 function go(i,P,s){
   if(i<n){
     for(let p=0;p<n;p++)if(!(P>>p&1)){
       let r=0;for(let j=0;j<i;j++)if(a[j]>p+1)r++;
       a[i]=p+1;go(i+1,P|(1<<p),s*sg(r));
     }
     return;
   }
   let c=[s];
   for(let j=1;j<n;j++)for(let i=0;i<j;i++){
      const A=BigInt(a[j]-a[i]),B=BigInt((i?a[i-1]:0)-a[j-1]),z=Array(c.length+1).fill(0n);
      for(let k=0;k<c.length;k++){z[k]+=A*c[k];z[k+1]+=B*c[k];}
      c=z;
   }
   for(let j=0;j<=M;j++)sum[j]+=c[j];
 }
 go(0,0,1n);
 const V=Array.from({length:n},(_,i)=>f(i)).reduce((a,b)=>a*b,1n);
 return sum.map(x=>{as(x%V===0n,"canonical coefficient integral");return x/V;});
}
const reference=[1n,3n,6n,10n,-1260n,-28224n,-352800n,114397920n,57973449600n,31664122063200n];
for(let n=1;n<=11;n++){
 const M=n*(n-1)/2,J=n<=10?M:Math.min(M,8);
 const [a,peak]=transfer(n,J);
 if(n<=8)as(a.join()===direct(n).join(),"direct polynomial "+n);
 if(J===M)as(a.reduce((x,y)=>x+y,0n)===reference[n-1],"prior t=1 value "+n);
 as(a[0]===f(n),"constant "+n);
 if(n>=2)as(a[1]===BigInt(M)*f(n-1),"linear "+n);
 if(n>=3)as(a[2]===-f(n-2)*BigInt(M*(n-2)*(n+1))/3n,"quadratic "+n);
 if(J===M&&n>=2){
   const sign=sg(M+n-1);
   as(a[M]===sign*f(n-1),"top "+n);
   as(a[M-1]===sign*f(n-2)*BigInt(M+1),"top-neighbor "+n);
   if(n>=3)as(a[M-2]===-sign*f(n-3)*BigInt(n)*(1n+b(n,3)),"third from top "+n);
 }
 console.log("n",n,"J",J,"maxStates",peak,"direct",n<=8,"c(1)",J===M?a.reduce((x,y)=>x+y,0n).toString():"not evaluated",
 "coefficients",a.map(String).join(","));
}
// Leading asymptotic coefficients from the formal product, independently in integers
// after taking D=(J+1)! as a common factor for a power of z.
const J=12,D=f(J+1),poly=Array(J+1).fill(0n);poly[0]=1n;
// Store scaled coefficients D^j * [z^j].
for(let h=1;h<=J;h++){
 const w=-sg(h)*D**BigInt(h)/f(h+1);
 for(let j=J;j>=h;j--)poly[j]+=w*poly[j-h];
}
const gcd=(x,y)=>y?gcd(y,x%y):x;
const reduced=poly.map((a,j)=>{
 const B=D**BigInt(j),g=gcd(a<0n?-a:a,B);
 return String(a/g)+"/"+String(B/g);
});
as(reduced.slice(0,6).join()==="1/1,1/2,-1/6,-1/24,1/80,-7/720","formal-product low coefficients");
console.log("asymptotic product rational coefficients up to 12:",reduced.join(","));
console.log("PASS all exact checks; earlier t=1 finite prefix only replayed");
