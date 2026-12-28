'use strict';
const crypto=require('node:crypto');
const kinds={x:0};
function C(n,k){if(k<0||k>n)return 0;let c=1;for(let i=1;i<=k;i++)c=c*(n-i+1)/i;return Math.round(c)}
function init(n) {
 const N=1<<n,M=3**n,pc=new Uint8Array(N),pow=Array.from({length:n},(_,i)=>3**i);
 for(let v=1;v<N;v++)pc[v]=pc[v>>1]+(v&1);
 const first=new Int16Array(M).fill(-1),second=new Int16Array(M),Lo=new Uint8Array(M),Hi=new Uint8Array(M),par=[];
 const denom=[];
 for(let f=0;f<M;f++){
  let u=0,v=0,x=f,ps=[];
  for(let i=0;i<n;i++,x=(x/3)|0){
   const t=x%3;
   if(t!==1)v|=1<<i;
   if(t===2)u|=1<<i;
   if(t)ps.push(f-t*pow[i]);
   else if(first[f]<0){first[f]=f+pow[i];second[f]=f+2*pow[i];}
  }
  Lo[f]=u;Hi[f]=v;par.push(ps);denom.push(C(n+pc[u],pc[u])*C(n+n-pc[v],n-pc[v]));
 }
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const scale=[...new Set(denom)].reduce((a,b)=>a/gcd(a,b)*b,1);
 if(!Number.isSafeInteger(scale*N*N))throw Error('arithmetic range');
 const weight=denom.map(t=>scale/t), on=new Uint8Array(M);
 const primes=F=>{
  for(let f=M-1;f>=0;f--)on[f]=first[f]<0?F[Lo[f]]:on[first[f]]&on[second[f]];
  let p=[];
  for(let f=0;f<M;f++)if(on[f]&&!par[f].some(t=>on[t]))p.push(f);
  return p;
 };
 return {N,pc,Lo,Hi,primes,weight,scale};
}
let seed=0x218acc73;function rn(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
const log=[], say=o=>{const line=JSON.stringify(o);log.push(line);console.log(line)};
for(let d=1;d<=8;d++){
 const {N,pc,primes,weight,scale}=init(d),F=new Uint8Array(N);
 let tables=0,cluster=0,downsets=0,pairs=0,minCharge=Number.MAX_SAFE_INTEGER,minPair=Number.MAX_SAFE_INTEGER;
 function check(kind) {
  const holes=Array.from(F.keys()).filter(x=>!F[x]),m=holes.length;
  const list=primes(F), w=list.reduce((s,x)=>s+weight[x],0);
  if(m===0){if(w!==scale)throw Error('empty holes');}
  else{
   const ch=scale*d*m-(d+1)*w;
   const pcSlack=scale*((d+1)*(1+C(m,2))-m)-(d+1)*w;
   if(ch<0||pcSlack<0)throw Error('negative compensation '+JSON.stringify({d,holes,w,ch,pcSlack}));
   minCharge=Math.min(minCharge,ch); minPair=Math.min(minPair,pcSlack);
   const variable=holes.reduce((u,x)=>u|(x^holes[0]),0), e=pc[variable];
   if(3*(e-1)<=d+1){
    if((d+1)*w>d*scale)throw Error('cluster violation');
    cluster++;
   }
  }
  if(kind==='downset'){
   if(m>0&&(d+1)*w>d*scale)throw Error('monotone violation');
   downsets++;
  }
  if(kind==='pair'){
   const [x,y]=holes, e=pc[x^y],r=pc[x&(x^y)],s=e-r;
   const expected=(d-e)*scale/(d+1)+2*r*s*scale/C(d+2,2)+(r*(r-1)+s*(s-1))*scale/(d+1)**2;
   if(expected!==w)throw Error('pair formula');
   pairs++;
  }
  tables++;
 }
 const cases=d<=4?2**N:4000;
 for(let it=0;it<cases;it++){
  if(d<=4)for(let x=0;x<N;x++)F[x]=(it>>>x)&1;
  else if(it%2===0){F.fill(1);for(let j=1+rn()%(3*d);j>0;j--)F[rn()%N]=0;}
  else {const threshold=rn()%100;for(let x=0;x<N;x++)F[x]=(rn()%100)<threshold?1:0;}
  check('truth');
 }
 for(let e=1;e<=d;e++)for(let a=0;a<=e;a++)for(let h=0;h<=d-e;h++){
  F.fill(1);const v=(1<<a)-1,u=(1<<e)-1, common=((1<<h)-1)<<e;
  F[v|common]=0;F[(u^v)|common]=0;check('pair');
 }
 for(let trial=0;trial<512;trial++){
  F.fill(1);const origin=rn()%N;
  for(let j=1+rn()%(d+1);j>0;j--){const S=rn()%N;for(let s=S;;s=(s-1)&S){F[s^origin]=0;if(s===0)break;}}
  check('downset');
  F.fill(1);let variables=0,size=rn()%(d+1);
  size=Math.min(size,Math.floor((d+4)/3));
  while(pc[variables]<size)variables|=1<<(rn()%d);
  for(let s=variables;;s=(s-1)&variables){if((rn()&3)!==0)F[s^origin]=0;if(s===0)break}
  check('embedded-cluster');
 }
 say({kind:'compensatedLocal',d,exhaustive:d<=4,tables,pairs,downsets,cluster,scale,minCharge,minPair});
}
for(let n=0;n<=5;n++){
 const {N,pc,Lo,Hi,primes}=init(n),F=new Uint8Array(N);
 const paths=[];
 function rec(m,y){if(m===N-1){paths.push(y);return}for(let i=0;i<n;i++)if(!(m>>i&1))rec(m|(1<<i),y.concat(m|(1<<i)))}
 rec(0,[0]);
 const row=Array.from({length:n+1},(_,a)=>Array.from({length:n+1},(_,b)=>C(n,b)*C(b,a)));
 const dp=Array(n+3).fill(0);
 for(let a=n;a>=0;a--){dp[a]=dp[a+1];for(let b=a;b<=n;b++)dp[a]=Math.max(dp[a],row[a][b]+dp[b+2]);}
 let caseCount=n<=4?2**N:30000,squareCount=0,convexCount=0,onlyLocal=0,maxPrime=0,maxLocal=0;
 function square(){
  for(let x=0;x<N;x++)if(F[x])for(let i=0;i<n;i++)if(!(x>>i&1))
   for(let j=i+1;j<n;j++)if(!(x>>j&1)){
    const a=x|(1<<i),b=x|(1<<j);
    if(F[a|(1<<j)]&&F[a]!==F[b])return false;
   }
  return true;
 }
 function components(){
  const id=new Int16Array(N).fill(-1);
  for(let x=0;x<N;x++)if(F[x]&&id[x]<0){
   const stack=[x];id[x]=x;
   while(stack.length){const u=stack.pop();for(let i=0;i<n;i++){const z=u^(1<<i);if(F[z]&&id[z]<0){id[z]=x;stack.push(z)}}}
  }
  for(let x=0;x<N;x++)if(F[x])for(let y=x;y<N;y++)if(id[y]===id[x]&&(x&y)===x){
   const v=x^y;
   for(let s=v;;s=(s-1)&v){if(id[s|x]!==id[x])return false;if(s===0)break}
  }
  return true;
 }
 for(let it=0;it<caseCount;it++){
  if(n<=4){for(let x=0;x<N;x++)F[x]=it>>>x&1;}
  else{const t=rn()%100;for(let x=0;x<N;x++)F[x]=rn()%100<t?1:0}
  const co=components(), sq=square(), p=primes(F), seen=new Uint8Array(n+1);
  if(co&&!sq)throw Error('component closure implies square closure');
  if(co)convexCount++;
  if(sq){
   squareCount++;if(!co)onlyLocal++;
   if(p.length>dp[0])throw Error('symmetric bound');
   let incidence=0;
   for(const path of paths){
    seen.fill(0);
    for(const f of p){
     const a=pc[Lo[f]],b=pc[Hi[f]];
     if(path[a]!==Lo[f]||path[b]!==Hi[f])continue;
     incidence+=row[a][b];
     if((a>0&&F[path[a-1]])||(b<n&&F[path[b+1]])||seen[a])throw Error('run not unique');
     seen[a]=1;
    }
   }
   if(incidence!==p.length*paths.length)throw Error('permutation incidence');
   maxLocal=Math.max(maxLocal,p.length);
  }
  maxPrime=Math.max(maxPrime,p.length);
 }
 say({kind:'chainSaturation',n,exhaustive:n<=4,caseCount,squareCount,convexCount,onlyLocal,maxPrime,maxLocal,symmetric:dp[0]});
}
console.log('ENTROPY_INTEGER_LT', (2n**11n*3n**33n*5n**15n < 7n**35n));
console.log('TABLE_DIGEST',crypto.createHash('sha256').update(log.join('\n')+'\n').digest('hex'));
