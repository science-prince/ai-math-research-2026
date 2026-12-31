// Exact decimal mask audit. Run: node width20-audit.js
// Math bounds and how this finite replay fits the proof: width20-notes.md.
"use strict";
const L=50400,D=20,allowed=new Set([0,1,4,7]);
const assert=(b,s)=>{if(!b)throw Error(s);};
function pow(a,e,p){let r=1;while(e){if(e%2)r=r*a%p;a=a*a%p;e=Math.floor(e/2);}return r;}
function bank(){
 const U=100000, sieve=new Uint8Array(U+1),list=[];
 for(let p=2;p*p<=U;p++)if(!sieve[p])for(let n=p*p;n<=U;n+=p)sieve[n]=1;
 for(let p=7;p<=U;p+=2)if(!sieve[p]&&pow(10,L,p)===1){
  let t=L;for(const q of [2,3,5,7])while(t%q===0&&pow(10,t/q,p)===1)t/=q;
  list.push([p,t]);
 }
 assert(list.length===82,"bank size");
 return list.sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
}
function quadratic(p){const R=new Uint8Array(p);for(let i=0;i<p;i++)R[i*i%p]=1;return R;}
function sixPrimeCertificate(){
 const checks=[97,353,449,641,673,1409], survivors=[[],[]], counts=[];
 for(let j=0;j<2;j++)for(let u=1;u<32;u+=2)survivors[j].push(u);
 for(const p of checks){
  assert(pow(10,1575*32,p)===1,"special period");
  for(let q=2;q*q<=p;q++)assert(p%q!==0,"special prime");
  const R=quadratic(p);
  for(let j=0;j<2;j++)survivors[j]=survivors[j].filter(u=>{
   const x=pow(10,1575*u,p),v=((1+x)*(1+pow(x,4,p))%p*(1+pow(x,8,p))+pow(x,j?10:6,p))%p;
   assert(Boolean(R[v])===(v===0||pow(v,(p-1)/2,p)===1),"special Euler");
   return R[v]===1;
  });
  counts.push([p,...survivors.map(a=>a.slice())]);
 }
 assert(!survivors[0].length&&!survivors[1].length,"degree-13 patches");
 return counts;
}
const gcd=(a,b)=>b?gcd(b,a%b):a;
const pg=(m,d)=>{const e=[0];for(let j=1;j<d;j++)if(m>>(j-1)&1)e.push(j);e.push(d);return e;};
const horner=(m,d,b,p)=>{let x=1;for(let i=d-2;i>=0;i--)x=(x*b+((m>>i)&1))%p;return (x*b+1)%p;};
function oddA(family,d){
 const C=family.map(([p,t])=>({p,t,R:quadratic(p),B:Array.from({length:t},(_,s)=>pow(10,s,p))}));
 let masks=0,left=0;
 for(let m=0;m<1<<(d-1);m++){
  if(!allowed.has(pg(m,d).length%9))continue;
  masks++;let S=[1],per=2;
  for(const {p,t,R,B} of C){
   if(!S.length)break;
   const T=per/gcd(per,t)*t,a=new Int8Array(t),G=[];
   for(const r of S)for(let s=r;s<T;s+=per){
    const j=s%t;if(!a[j])a[j]=R[horner(m,d,B[j],p)]?1:-1;
    if(a[j]===1)G.push(s);
   }
   S=G;per=T;
  }
  if(S.length)left++;
 }
 return [masks,left];
}
function oddSetupB(family){
 const width=Array.from({length:L/2},(_,j)=>2*j+1);
 const bit=width.map((_,i)=>1n<<BigInt(i)),full=(1n<<BigInt(L/2))-1n;
 const bank=family.map(([p,t])=>{
  for(let q=2;q*q<=p;q++)assert(p%q!==0,"trial prime "+p);
  const orbit=[1];for(let b=10%p;b!==1;b=b*10%p)orbit.push(b);
  assert(orbit.length===t&&L%t===0,"orbit/order "+p);
  const groups=Array(t).fill(0n);
  for(let j=0;j<width.length;j++)groups[width[j]%t]|=bit[j];
  const rows=[];
  for(let r=0;r<t;r++)if(groups[r]){
   const P=new Uint32Array(D+1);P[0]=1;for(let j=1;j<=D;j++)P[j]=P[j-1]*orbit[r]%p;
   rows.push([groups[r],P]);
  }
  const memo=new Int8Array(p);memo[0]=1;
  return {p,t,rows,memo};
 }).sort((a,b)=>a.t-b.t||b.p-a.p);
 return {bank,full};
}
function oddB({bank,full},d){
 const e=[0,d];let masks=0,left=0;
 function visit(j){
  if(j<d){visit(j+1);e.push(j);visit(j+1);e.pop();return;}
  if(!allowed.has(e.length%9))return;
  masks++;let live=full;
  for(const {p,rows,memo} of bank){
   if(!live)break;
   let next=0n;
   for(const [pattern,P] of rows){
    const z=live&pattern;if(!z)continue;
    let u=0;for(const i of e)u+=P[i];u%=p;
    if(!memo[u])memo[u]=pow(u,(p-1)/2,p)===1?1:-1;
    if(memo[u]===1)next|=z;
   }
   live=next;
  }
  if(live)left++;
 }
 visit(1);return [masks,left];
}
function bound(d,r,f){return 2n+2n*BigInt(4*(f*r+1))**BigInt(1+Math.floor(d/(2*r)));}
const small=[3,11,37,101,7,41,73,97,353,449,641,673,1409,19,13,29,17,61,127,211,241,271,281,401,421,601,631,701,1009,1051,1201,1601,1801,1933,2161,2521,2689,2801,3169,3361,3541,4201,4649,5051,6301,7841,8929,9091,9901,10837,12601,14401,20161,21401,21601,23311,25601]
 .map(p=>({p,R:quadratic(p),B:Array.from({length:46},(_,s)=>pow(10,s,p))}));
function evenA(d){
 const f=d%2+1, counts=Array(46).fill(0);
 for(let m=0;m<1<<(d-1);m++){
  const e=pg(m,d);if(!allowed.has(e.length%9))continue;
  const cap=bound(d,d-e.at(-2),f);
  for(let u=1,b=10n;b<=cap;u++,b*=10n){
   const s=u*f;counts[s]++;
   assert(small.some(({p,R,B})=>R[horner(m,d,B[s],p)]===0),"uncovered finite seed A");
  }
 }
 return counts.map((n,s)=>[s,n]).filter(x=>x[1]);
}
const P=Array.from({length:46},(_,s)=>Array.from({length:D+1},(_,j)=>10n**BigInt(s*j)));
const upper=Array.from({length:461},(_,i)=>10n**BigInt(i));
function sqrt(n,x){for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}}
function evenB(d){
 const f=d%2+1, cap=Array.from({length:d},(_,j)=>{
  let A=1n;for(let i=0;i<=Math.floor(d/(2*(j+1)));i++)A*=BigInt(4*(f*(j+1)+1));
  return 2n+2n*A;
 });
 const max=cap.reduce((a,b)=>a>b?a:b), counts=[];
 for(let u=1,B=10n;B<=max;u++,B*=10n){
  const s=u*f, table=P[s], init=upper[Math.floor(d*s/2)+1];
  const caps=cap.map(A=>A>=B);let N=0;
  function walk(j,k,g,n){
   if(!j){
    if(!caps[g-1]||!allowed.has(k%9))return;
    const x=sqrt(n,init);
    assert(x*x<n&&(x+1n)*(x+1n)>n,"square or sqrt failure B");
    N++;return;
   }
   walk(j-1,k,g,n);walk(j-1,k+1,g===d?d-j:g,n+table[j]);
  }
  walk(d-1,2,d,1n+table[d]);if(N)counts.push([s,N]);
 }
 return counts;
}
const family=bank(),makeB=oddSetupB(family), wantOdd=[0,1,6,21,93,462,2157,8893,33287,119358];
const wantSeeds=[0,0,2,8,14,26,62,137,392,805,2254,4875,12383,23342,54593,104357,243402,421752,953597,1678101];
console.log("L=",L,"odd_classes=",L/2,"prime_bank=",JSON.stringify(family));
console.log("degree-13 six-prime progressive survivor lists=",JSON.stringify(sixPrimeCertificate()));
let total=0;
for(let d=1;d<=D;d++){
 if(d%2){const a=oddA(family,d),b=oddB(makeB,d);assert(a.join()===b.join()&&a[0]===wantOdd[(d-1)/2]&&!a[1],"odd A/B "+d);console.log("odd",d,"masks",a[0],"survivors",a[1]);}
 const a=evenA(d),b=evenB(d),n=a.reduce((x,y)=>x+y[1],0);total+=n;
 assert(JSON.stringify(a)===JSON.stringify(b)&&n===wantSeeds[d-1],"even A/B "+d);
 console.log("even-leading",d,"seeds",n,JSON.stringify(a));
}
console.log("PASS all degree<=20, even-leading finite seed count",total,"; structural scope only");
