'use strict';
const assert=require('node:assert/strict');
function choose(n,k){if(k<0||k>n)return 0n;let x=1n;
 for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);return x;}
function Wtable(n) {return Array.from({length:n+1},(_,l)=>Array.from({length:n+1},(_,h)=>h>=l?choose(n,l)*choose(n-l,h-l):0n));}
function cap(n,k){return k<0?0n:choose(n,k)*choose(k,k>>1)+cap(n,Math.ceil(k/2)-2);}
function S(n){if(n===0||n===1)return 1n;if(n===2)return 2n;
 const a=Math.floor((n+1)/3),c=Math.floor((n+2)/3),b=n-c;
 return choose(n,a)*choose(n-a,b-a)+cap(n,a-2)+cap(n,c-2);}
function dp(n,collect=false){
 const m=n-1,W=Wtable(m),D=n+1,idx=(a,b)=>(a+1)*D+(b+1);
 let prev=new Map([[idx(-1,-1),[0n,1n,[]]]]);
 for(let k=0;k<=n;k++){
  const now=new Map();
  for(const [id,[s,count,paths]] of prev){
   const x=Math.floor(id/D)-1,y=id%D-1;
   for(let mask=0;mask<(k===n?1:4);mask++){
    const u=mask&1?x<0?k:x:-1,v=mask&2?y<0?k:y:-1;
    let t=s;
    if(x>=0&&u<0&&(y<0||x<y)) t+=W[x][k-1];
    if(y>=0&&v<0&&(x<0||y<x)) t+=W[y][k-1];
    if(x>=0&&y>=0&&(u<0||v<0)) t+=W[Math.max(x,y)][k-1];
    const id2=idx(u,v),old=now.get(id2);
    if(!old||t>=old[0]){
     const added=collect?(k===0?Array.from([String(mask)]):paths.map(p=>p+(k===n?'':String(mask)))):[];
     if(!old||t>old[0]) now.set(id2,[t,count,added]);
     else {old[1]+=count;if(collect)old[2].push(...added);}
    }
   }
  }
  prev=now;
 }
 return prev.get(idx(-1,-1));
}
function brute(n) {
 const N=1<<n,F=N-1,m=n-1,r=new Uint8Array(N);
 for(let x=1;x<N;x++)r[x]=r[x&(x-1)]+1;
 const cb=Array.from({length:3**n},()=>null);
 const power=Array.from({length:n},(_,i)=>3**i), id=new Uint32Array(N);
 for(let x=1;x<N;x++)id[x]=id[x&(x-1)]+power[31-Math.clz32(x&-x)];
 for(let p=0;p<N;p++)for(let d=F^p;;d=(d-1)&(F^p)){
  const h=p|d,v=[],e=[],q=id[p]+2*id[d];
  for(let s=d;;s=(s-1)&d){const x=p|s;v.push(r[x>>1]+((x&1)?n:0));if(!s)break;}
  for(let s=p;s;s&=s-1)e.push(q+id[s&-s]);
  for(let s=F^h;s;s&=s-1)e.push(q+2*id[s&-s]);
  cb[q]=[Array.from(new Set(v)),e];
  if(!d)break;
 }
 const yes=new Uint8Array(3**n);
 let best=-1,num=0;
 for(let q=0;q<1<<(2*n);q++){
  for(let id=0;id<cb.length;id++)yes[id]=cb[id][0].every(x=>(q>>x)&1);
  let ans=0;
  for(let id=0;id<cb.length;id++)if(yes[id]&&!cb[id][1].some(x=>yes[x]))ans++;
  if(ans>best){best=ans;num=1;}else if(ans===best)num++;
 }
 return [BigInt(best),BigInt(num)];
}
function symByRuns(n){
 const W=Wtable(n),s=[0n],paths=[[0n]];
 for(let k=1;k<=n+1;k++){
   let val=s[k-1],p=paths[k-1].slice();
   for(let l=0;l<k;l++){
     const j=Math.max(0,l-1),v=s[j]+W[l][k-1];
     if(v>=val){
       const bits=((1n<<BigInt(k-l))-1n)<<BigInt(l);
       if(v>val){val=v;p=[];}
       p.push(...paths[j].map(q=>q|bits));
     }
   }
   s[k]=val;paths[k]=p;
 }
 return [s[n+1],paths[n+1]];
}
function cofactorProfiles(n,src){
 const y=new Set();
 for(const u of src){
  let a='',b='';
  for(let k=0;k<n;k++){
   const x=Number((u>>BigInt(k))&1n),t=Number((u>>BigInt(k+1))&1n);
   a+=String(x+2*t);b+=String(t+2*x);
  }
  y.add(a);y.add(b);
 }
 return y;
}
const fac=[1n];for(let n=1;n<=256;n++)fac[n]=fac[n-1]*BigInt(n);
const T=(m,k)=>fac[m]/(fac[m-k]*fac[k>>1]*fac[Math.ceil(k/2)]);
const M=n=>fac[n]/(fac[Math.floor(n/3)]*fac[Math.floor((n+1)/3)]*fac[Math.floor((n+2)/3)]);
assert(10n*512n*247n**6n<9n*729n*240n**6n);
assert(9n*43n<10n*41n);
assert(249n**6n*80n**4n<2n*240n**6n*79n**4n);
assert(126n*127n<2n*120n*121n);
for(let n=120;n<=125;n++){
 const m=n-1,w=Math.floor(n/3),Ac=18n*BigInt(w+1)*T(m,m>>1),Bc=18n*BigInt(n*(n+1))*T(m,w+1);
 assert(Ac<=M(m));assert(Bc<M(n));
 console.log('threshold n='+n+' coarse='+Ac+'<='+M(m)+' fine='+Bc+'<'+M(n));
}
let triples=0,balanced=0,second=0;
for(let n=3;n<=128;n++){
 const m=n-1,U=M(n), g0=(x,y)=>Math.max(1,Math.floor((x-y)/2));
 const score=(a,b,c)=>fac[m]/(fac[a]*fac[b]*fac[c]);
 for(let a=1;a<=m-1;a++)for(let c=1;c<=m-a;c++){
  const b=m-a-c,g=g0(a,b),t=g0(c,b);
  const q=score(a,b,c)+score(a-g,b+g,c)+score(a,b+t,c-t);
  const x=Math.max(a,b+1,c)-Math.min(a,b+1,c)<=1;
  assert.equal(q===U,x);
  if(!x)assert((U-q)*BigInt(n*(n+1))>=U);
  else {
   ++balanced;
   assert.equal(g,1);assert.equal(t,1);
   if(a>=2){assert((score(a-1,b+1,c)-score(a-2,b+2,c))*BigInt(n*(n+1))>=U);++second;}
   if(c>=2){assert((score(a,b+1,c-1)-score(a,b+2,c-2))*BigInt(n*(n+1))>=U);++second;}
  }
  ++triples;
 }
}
console.log('crossingShapes='+triples+' balanced='+balanced+' secondArmGap='+second+' violations=0');
let last=0,maxCount=0n,computed=0,patterns=0n;
for(let n=1;n<=128;n++){
 const [v,num,paths]=dp(n,n<=13);
 assert.equal(v,S(n),'n='+n);
 const [v2,profs]=symByRuns(n);assert.equal(v2,v);
 const expect=cofactorProfiles(n,profs);
 assert.equal(BigInt(expect.size),num);
 if(n<=6){assert.deepEqual(brute(n),[v,num]);}
 if(n<=13){assert.equal(BigInt(paths.length),num);assert.deepEqual(new Set(paths),expect);
   console.log('n='+n+' optimum='+v+' maximizers='+num+' profiles='+paths.join(','));}
 else if(n<=33||n%8===0) console.log('n='+n+' optimum='+v+' maximizers='+num);
 if(num>maxCount){maxCount=num;last=n;}
 patterns+=num;computed++;
}
console.log('TOTAL exactCofactorDP='+computed+' independentLiteralDimensions=6 exactSignedMaximizerProfiles='+patterns+
  ' maximumMultiplicity='+maxCount+' firstDimensionAtMaximumMultiplicity='+last+' violations=0');
