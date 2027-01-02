"use strict";
// Independent Burnside count; no tournament generator or canonical labeller.
const assert = require("node:assert/strict");
function* parts(n, m=1) {
  if(n===0) yield [];
  for(let j=m;j<=n;j++)for(const q of parts(n-j,j))yield [j,...q];
}
const fact=n=>n<2?1n:BigInt(n)*fact(n-1);
const gcd=(a,b)=>b?gcd(b,a%b):a;
function centralizer(p) {
  const m=new Map();
  for(const j of p)m.set(j,(m.get(j)||0)+1);
  let z=1n;for(const [j,k] of m)z*=BigInt(j)**BigInt(k)*fact(k);
  return z;
}
function allClasses(n, twist) {
  let sum=0n;
  for(const p of parts(n)) {
    if(twist?(p.filter(x=>x===1).length>1 || p.some(x=>x!==1 && x%4!==2)):
             p.some(x=>x%2!==1))continue;
    let r=0;
    for(let i=0;i<p.length;i++) {
      r+=Math.floor(p[i]/2);
      for(let j=0;j<i;j++)r+=gcd(p[i],p[j]);
    }
    sum+=(fact(n)/centralizer(p))*(1n<<BigInt(r));
  }
  assert.equal(sum%fact(n),0n);
  return Number(sum/fact(n));
}
function C(n,k) {
  let v=1;
  for(let j=1;j<=k;j++)v=v*(n+1-j)/j;
  return v;
}
function labelled(n, lo) {
  const hi=n-1-lo, memo=new Map();
  function go(s) {
    if(!s.length)return 1;
    const k=s.join(",");
    if(memo.has(k))return memo.get(k);
    const first=s[0], groups=[];
    if(first+s.length-1<lo || s[s.length-1]>hi)return 0;
    for(const d of s.slice(1)){
      if(groups.length && groups.at(-1)[0]===d)groups.at(-1)[1]++;
      else groups.push([d,1]);
    }
    let count=0;
    function choose(i,s0,w,m) {
      if(i===groups.length) {
        if(first+w>=lo && first+w<=hi)count+=m*go(s0.toSorted((a,b)=>a-b));
        return;
      }
      const [d,k]=groups[i];
      for(let j=0;j<=k;j++){
        if(first+w+j>hi)break;
        choose(i+1,s0.concat(Array(j).fill(d),Array(k-j).fill(d+1)),w+j,m*C(k,j));
      }
    }
    choose(0,[],0,1);
    memo.set(k,count);
    return count;
  }
  return go(Array(n).fill(0));
}
function fixedHistogram(p,twist) {
  const n=p.reduce((a,b)=>a+b,0), perm=[], chosen=new Set(), edges=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)edges.push([a,b]);
  for(const k of p){const q=perm.length;for(let i=0;i<k;i++)perm.push(q+(i+1)%k);}
  const D=[];
  for(const [a,b] of edges) {
    if(chosen.has(a*n+b))continue;
    let x=a,y=b,bit=1;
    const win=[],lose=[];
    do {
      const key=x*n+y;
      assert(!chosen.has(key));chosen.add(key);
      win.push(bit?x:y);lose.push(bit?y:x);
      const u=perm[x],v=perm[y];
      bit^=+(u>v)^+twist;
      x=Math.min(u,v);y=Math.max(u,v);
    } while(x!==a || y!==b);
    if(bit!==1)return Array(5).fill(0);
    D.push([win,lose]);
  }
  const out=new Uint8Array(n), cnt=Array(5).fill(0);
  function go(i) {
    if(i===D.length) {
      let m=n;
      for(const x of out)m=Math.min(m,x,n-1-x);
      cnt[m]++;
      return;
    }
    for(const row of D[i]) {
      for(const x of row)out[x]++;
      go(i+1);
      for(const x of row)out[x]--;
    }
  }
  go(0);
  return cnt;
}
function thresholds(n,twist) {
  const raw=Array(5).fill(0n);
  for(const p of parts(n)) {
    if(!twist&&p.every(x=>x===1)){
      for(let d=2;d<=4;d++)raw[d]+=BigInt(labelled(n,d));
      continue;
    }
    if(twist?(p.filter(x=>x===1).length>1 || p.some(x=>x!==1 && x%4!==2)):
             p.some(x=>x%2!==1))continue;
    const hist=fixedHistogram(p,twist), mult=fact(n)/centralizer(p);
    for(let d=2;d<=4;d++)raw[d]+=mult*BigInt(hist.slice(d).reduce((a,b)=>a+b,0));
  }
  return raw.map(s=>{
    assert.equal(s%fact(n),0n);
    return Number(s/fact(n));
  });
}
const a=[],b=[],s=[0],z=[0];
for(let j=0;j<=9;j++) {a[j]=allClasses(j,false);b[j]=allClasses(j,true);}
for(let j=1;j<=9;j++) {
  let v=a[j],w=b[j]-(j%2===0?a[j/2]:0);
  for(let k=1;k<j;k++)v-=s[k]*a[j-k];
  for(let k=1;2*k<j;k++)w-=a[k]*z[j-2*k];
  s[j]=v;z[j]=w;
}
const f=thresholds(9,false), r=thresholds(9,true), tr=Array(5).fill(0);
tr[1]=(s[9]+z[9]-f[2]-r[2])/2;
for(let j=2;j<=4;j++)tr[j]=(f[j]+r[j]-(f[j+1]||0)-(r[j+1]||0))/2;
assert.deepEqual(tr,[0,39573,45365,5444,15]);
console.log(JSON.stringify({allClasses:a,selfConverse:b,strong:s,strongSelfConverse:z,
    nonTwistedThresholds:f,twistedThresholds:r,strongReversalByMinSemiDegree:tr,
    requiredForOrder12:tr[1]+tr[2]}));
