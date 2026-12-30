"use strict";
// Exact t-grid isolation after the cyclotomic cofactor truncation.
const Q=238448270253n,U=1378935720697n,S=10n**15n;
const S2=S*S,S3=S2*S,S4=S3*S,S5=S4*S,S6=S3*S3,tmin=6201n,tmax=11131n,Lo=tmin*S,Hi=tmax*S;
const cd=(a,b)=>-fd(-a,b),fd=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b);
const ok=c=>{if(!c)throw Error("exact invariant");};
const mod=(a,m)=>(a%m+m)%m,pow4=i=>4n**BigInt(i);
const B=[1n],K=15;
for(let k=1;k<=K;k++){
 let product=0n,cubic=0n;
 for(let i=1;i<k;i++)product+=B[i]*B[k-i];
 for(let i=0;i<k;i++)for(let j=0;j<k-i;j++)cubic+=B[i]*B[j]*B[k-1-i-j];
 ok((4n*cubic-product)%4n===0n);
 B.push((4n*cubic-product)/2n);
}
const P=Array(K+1).fill(0n);P[0]=1n;
for(let j=1;j<=K;j++)for(let i=j;i<=K;i++)P[i]+=P[i-j];
const env=B.map((_,i)=>B.slice(0,i+1).reduce((z,b,j)=>z+(b<0n?-b:b)*pow4(i-j)*P[i-j],0n));
function first(L,H,p){while(L<H){const m=(L+H)/2n;if(p(m))H=m;else L=m+1n;}return L;}
for(const [k,r,D,E,hMax,prevMax,tailMax] of [
 [10,2,2n**18n,10n**8n,508n,247n,126n],
 [12,2,2n**22n,10n**7n,2334n,1073n,509n],
 [15,1,2n**25n,10n**9n,26963n,11742n,5188n],
]){
 ok(env[k]<hMax*pow4(k)&&env[k-1]<prevMax*pow4(k-1));
 ok(env.slice(0,k-1).every((x,i)=>x*Q<tailMax*(Q-1n)*pow4(i)));
 ok(tmin**3n<Q&&tmax**3n>U);
 const e=BigInt(6-r);
 ok(D*E*(3n*Q*Q+tailMax*tmin**e)<Q*Q*tmin**e);
 // Bound b-D/t^(3-r) by 1/10 for r=2, by <4 for r=1.
 const td=tmin**BigInt(6-r);
 const top=D*hMax*Q*td*E+D*Q*Q*E+D*prevMax*td*E+Q*td;
 const bottom=Q*Q*td*E;
 ok(r===2?10n*top<bottom:top<4n*bottom);
 if(r===1)ok(100n*D>27n*tmax*tmax&&100n*D<90n*tmin*tmin);
 const ds=Array.from({length:k},(_,j)=>j+1).filter(x=>x%2&&(r===2||x%3));
 const low=r===2?cd(10n*D-tmax,10n*tmax):-4n,high=r===2?fd(10n*D+tmin,10n*tmin):4n;
 if(r===1)ok(D<tmin*tmin);
 let patterns=0,trials=0,hits=0;
 for(let idx=0;idx<3**ds.length;idx++){
  let v=idx,p=Array(k+1).fill(0n),a=0n;p[0]=1n;
  for(const d of ds){
   let e0=v%3-1;v=Math.floor(v/3);
   if(d===1)a=BigInt(-e0);
   if(e0>0)for(let n=k;n>=d;n--)p[n]-=p[n-d];
   if(e0<0)for(let n=d;n<=k;n++)p[n]+=p[n-d];
  }
  for(const s of [1n,-1n]){
   patterns++;
   const H=p.map((_,n)=>{
    const z=D*B.slice(0,n+1).reduce((a,b,j)=>a+s**BigInt(j+1)*b*pow4(n-j)*p[n-j],0n);
    ok(z%pow4(n)===0n);return z/pow4(n);
   });
   const h=H[k],prev=H[k-1],residue=mod(-H.reduce((n,c)=>n+c,0n),8n);
   for(let b=low+mod(residue-low,8n);b<=high;b+=8n){
    trials++;
    let lo=Lo,hi=Hi;
    if(r===2){
     const x=fd(D*10n*S,10n*b+1n),y=cd(D*10n*S,10n*b-1n);
     if(x>lo)lo=x;if(y<hi)hi=y;
    }
    if(lo>hi)continue;
    const isInc=r===1&&b<=0n;
    function beyond(t,latter){
     const t2=t*t,t3=t2*t,t4=t2*t2,t6=t3*t3;
     const den=S3*t3,num=(r===2?D*t4*t*S+D*a*S4*t2:D*S2*t4+D*a*S5*t)-h*den-prev*S6-b*t6;
     return isInc?(latter?num*E>den:num*E>=-den):(latter?num*E<-den:num*E<=den);
    }
    const i=first(lo,hi+1n,t=>beyond(t,false)),j=first(lo,hi+1n,t=>beyond(t,true));
    if(i>hi||j<i)continue;
    let q0=cd((i-1n)**3n,S3),q1=(j<hi?j:hi)**3n/S3;
    if(q0<=Q)q0=Q+1n;if(q1>U)q1=U;
    for(let q=q0+mod(1n-q0,24n);q<=q1;q+=24n){
     hits++;console.log("POSSIBLE",k,idx,String(s),String(b),String(q));
    }
   }
  }
 }
 ok(hits===0);
 console.log("k",k,"patterns",patterns,"trials",trials,"q_grid_hits",hits);
}
