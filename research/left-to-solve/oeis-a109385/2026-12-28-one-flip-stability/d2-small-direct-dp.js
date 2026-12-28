'use strict';
const Ctab=Array.from({length:31},(_,n)=>Array.from({length:n+1},(_,k)=>{
 let z=1n;for(let i=1n;i<=BigInt(k);i++)z=z*(BigInt(n)+1n-i)/i;
 if(z>BigInt(Number.MAX_SAFE_INTEGER))throw Error('unsafe binomial');
 return Number(z);
}));
const C=(n,k)=>Ctab[n][k];
const supFor=[1,2,4,8,3,5,10,12,15],supList=Object.fromEntries(supFor.map(s=>[s,supFor.filter(t=>(s&t)===s&&[1,2,4,8].includes(s)?[3,5,10,12].includes(t):[3,5,10,12].includes(s)?t===15:false)]));
const faceList=Array.from({length:16},(_,v)=>supFor.filter(s=>(s&v)===s));
function work(m){
 if(9n*3n**BigInt(m)>BigInt(Number.MAX_SAFE_INTEGER))throw Error('unsafe integer accumulation');
 const n=m+2,L=m+3,n2=L*L,n3=L*L*L,size=n3*L;
 const weights=Array.from({length:m+2},(_,a)=>Array.from({length:m+1},(_,b)=>a>=1&&b>=a-1?C(m,b)*C(b,a-1):0));
 const symDP=Array(n+3).fill(0);for(let a=n;a>=0;a--){symDP[a]=symDP[a+1];for(let b=a;b<=n;b++)symDP[a]=Math.max(symDP[a],C(n,b)*C(b,a)+symDP[b+2]);}
 const sym=symDP[0];
 let tA=new Float64Array(size).fill(-1),tB=new Float64Array(size).fill(-1);
 tA[0]=0;
 const st=new Int16Array(16),gain=new Float64Array(16),digit=new Int16Array(4),stride=[1,L,n2,n3],ind=new Int32Array(16);
 let traversed=0,largest=0;
 for(let k=0;k<=m+1;k++){
  tB.fill(-1);let states=0;
  for(let a=0;a<=k;a++)for(let b=0;b<=k;b++)for(let c=0;c<=k;c++)for(let d=0;d<=k;d++){
   const key=a+L*b+n2*c+n3*d,best=tA[key];
   if(best<0)continue;
   states++;
   const mask=(a>0?1:0)|(b>0?2:0)|(c>0?4:0)|(d>0?8:0);
   let valueAll=0;gain.fill(0);
   st[1]=a;st[2]=b;st[4]=c;st[8]=d;st[3]=Math.max(a,b);st[5]=Math.max(a,c);st[10]=Math.max(b,d);st[12]=Math.max(c,d);st[15]=Math.max(a,b,c,d);
   for(const s of faceList[mask]){
    const ss=st[s];
    if(supList[s].some(t=>(mask&t)===t&&st[t]===ss))continue;
    const w=weights[ss][k-1];gain[s]=w;valueAll+=w;
   }
   for(let h=1;h<16;h<<=1)for(let j=0;j<16;j++)if(j&h)gain[j]+=gain[j^h];
   if(k===m+1) {
    const val=best+valueAll;if(val>tB[0])tB[0]=val;
    continue;
   }
   digit[0]=a||k+1;digit[1]=b||k+1;digit[2]=c||k+1;digit[3]=d||k+1;
   ind[0]=0;
   for(let j=1;j<16;j++){
    const low=j&-j,u=31-Math.clz32(low);
    const pos=ind[j^low]+digit[u]*stride[u];ind[j]=pos;
    const val=best+valueAll-gain[j];
    if(val>tB[pos])tB[pos]=val;
   }
   const v=best+valueAll;if(v>tB[0])tB[0]=v;
  }
  traversed+=states;largest=Math.max(largest,states);
  const tmp=tA;tA=tB;tB=tmp;
 }
 if(m<=4){
  // Completely independent Cartesian truth-table enumeration on four rank rows.
  let brute=0;const limit=1<<(m+1);
  for(let a=0;a<limit;a++)for(let b=0;b<limit;b++)for(let c=0;c<limit;c++)for(let d=0;d<limit;d++){
   const M=new Int16Array(16);M[1]=a;M[2]=b;M[4]=c;M[8]=d;M[3]=a&b;M[5]=a&c;M[10]=b&d;M[12]=c&d;M[15]=a&b&c&d;
   let sc=0;for(const s of supFor){
    let l=-1;
    for(let k=0;k<=m+1;k++){
     if(k<=m&&(M[s]>>k&1)){if(l<0)l=k;}
     else if(l>=0){
      const required=((1<<(k-l))-1)<<l;
      if(!supList[s].some(t=>(M[t]&required)===required))sc+=weights[l+1][k-1];
      l=-1;
     }
    }
   }if(sc>brute)brute=sc;
  }
  if(brute!==tA[0])throw Error('DP and brute mismatch m='+m+': '+tA[0]+' vs '+brute);
 }
 console.log(JSON.stringify({m,n,states:traversed,largest,maxTwoDistinguished:tA[0],symmetric:sym,match:tA[0]===sym,independentBrute:m<=4}));
 if(tA[0]!==sym)throw Error('non-symmetric optimum');
}
for(let m=0;m<=28;m++)work(m);
