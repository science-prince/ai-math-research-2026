'use strict';
const assert=require('node:assert/strict');
function C(n,k){
  if(k<0||k>n)return 0n;let x=1n;
  for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);
  return x;
}
function runs(profile,n){
  const g=[];
  for(let i=0;i<=n;i++)if(profile>>i&1){
    const a=i;while(i<n&&(profile>>(i+1)&1))i++;
    g.push([a,i]);
  }
  return g;
}
function w(n,a,b){return C(n,a)*C(n-a,b-a);}
function score(g,n){return g.reduce((x,[a,b])=>x+w(n,a,b),0n);}
function opt(n){
  const D=[],P=[];
  for(let b=0;b<=n;b++){
    D[b]=b?D[b-1]:0n;P[b]=[-1];
    for(let a=0;a<=b;a++){
      const q=w(n,a,b)+(a>1?D[a-2]:0n);
      if(q>D[b]){D[b]=q;P[b]=[a];}
      else if(q===D[b])P[b].push(a);
    }
  }
  function ls(b){
    if(b<0)return [[]];
    return P[b].flatMap(a=>a<0?ls(b-1):ls(a-2).map(l=>[...l,[a,b]]));
  }
  const g=ls(n);
  for(const y of g)assert.equal(score(y,n),D[n]);
  if(n<=10){
    const e=[];
    for(let p=0;p<(2<<n);p++){
      const y=runs(p,n),s=score(y,n);
      assert(s<=D[n]);
      if(s===D[n])e.push(JSON.stringify(y));
    }
    assert.deepEqual(e.sort(),g.map(y=>JSON.stringify(y)).sort());
  }
  return [D[n],g];
}
function pop(x){let s=0;while(x){x&=x-1;s++;}return s;}

function makeFaceFixture(n,profile,t){
  const rank=[];
  for(let x=0;x<1<<n;x++)if(pop(x)===t)rank.push(x);
  const live=new Map(rank.map((x,j)=>[x,1n<<BigInt(j)])),bases=[],all=[];
  const powers=Array.from({length:n},(_,i)=>3**i);
  for(let k=0;k<3**n;k++){
    const parents=[];let L=0,U=0,q=k;
    for(let i=0;i<n;i++){
      const d=q%3;q=(q-d)/3;
      if(d===1)L|=1<<i;if(d!==0)U|=1<<i;
      if(d!==2)parents.push(k+(2-d)*powers[i]);
    }
    let valid=true;const b=pop(U),a=pop(L);
    for(let j=a;j<=b;j++)if(j!==t&&!(profile>>j&1)){valid=false;break;}
    if(!valid){all.push(null);continue;}
    let need=0n;
    if(a<=t&&t<=b){
      const free=U^L;
      for(let z=free;;z=(z-1)&free){
        if(pop(z)+a===t)need|=live.get(z|L);
        if(!z)break;
      }
    }
    const obj={need,parents};bases.push(obj);all.push(obj);
  }
  const grouped=bases.map(({need,parents})=>[need,parents.filter(k=>all[k]!==null).map(k=>all[k].need)]);
  function literal(mask){
    let s=0;for(const [need,parents] of grouped)
      if((need&mask)===need&&parents.every(p=>(p&mask)!==p))s++;
    return s;
  }
  function allScores(){
    assert(rank.length<=21);
    const dim=rank.length,tab=new Int32Array(1<<dim);
    let terms=0;
    for(const [need,parents] of grouped){
      if(parents.includes(need))continue;
      const idx=[Number(need)],sgn=[1];
      for(const p of new Set(parents)){
        const pp=Number(p);
        for(let j=idx.length-1;j>=0;j--){idx.push(idx[j]|pp);sgn.push(-sgn[j]);}
      }
      for(let j=0;j<idx.length;j++)tab[idx[j]]+=sgn[j];
      terms+=idx.length;
    }
    assert(terms<2**31);
    for(let b=1;b<tab.length;b<<=1)for(let i=0;i<tab.length;i+=b<<1)
      for(let j=i;j<i+b;j++)tab[j+b]+=tab[j];
    return {tab,terms};
  }
  return {rank,literal,allScores};
}

let profiles=0,positive=0,zerozero=0,tight=0,witness=null,lim=136;
for(let n=2;n<=lim;n++){
  const [max,G]=opt(n);
  profiles+=G.length;
  for(const g of G)for(let j=0;j+1<g.length;j++){
    const [a,b]=g[j],[c,d]=g[j+1];if(c!==b+2)continue;
    if(a===b&&c===d){zerozero++;continue;}
    if(a!==b&&c!==d)continue;
    const [u,v,r,L,R]=a===b?[b+1,n-b-1,d-c,w(n,a,b),w(n,c,d)]:
      [n-b-1,b+1,b-a,w(n,c,d),w(n,a,b)];
    assert(v>=2*r);
    assert(BigInt(u-r)*R<=BigInt(r+1)*L);
    assert(BigInt(v)*L*BigInt(u+2)<=R*BigInt(u+2-r));
    assert(r>=u);
    if(r===u){tight++;witness??={n,u,v,r,max:String(max),g};}
    positive++;
  }
}
console.log('exact symmetric singleton-bridge transfer inequalities',JSON.stringify({lim,profiles,positive,zerozero,tight,witness}));
function raw(n,t,r,A){
  const lower=new Map(),upper=new Map(),sel=new Set(A),u=t,v=n-u,K=r+2;
  let score=0n;
  for(const x of A)for(let j=0;j<n;j++){
    const y=x^(1<<j),g=(x>>j&1)?lower:upper;
    g.set(y,(g.get(y)||0)+1);
  }
  if(r===0){
    let twice=0n;
    for(const G of [lower,upper])for(const h of G.values())
      twice+=C(h,2)-(h>=2?2n:0n);
    assert(twice%2n===0n);
    return {score:twice/2n,high:false,rej:0n,claims:0n};
  }
  let lowerChange=0n,cross=0n,claims=0n,rej=0n,high=false;
  for(const h of lower.values())if(h>=2){
    lowerChange--;
    cross+=C(h,Math.min(h,K));
    if(h>=K){claims+=BigInt(K)*C(h,K);high=true;}
  }
  for(const x of A){
    const rest=((1<<n)-1)^x;
    for(let J=rest;J;J=(J-1)&rest)if(pop(J)===r+1){
      for(let I=x;I;I&=I-1){
        const i=I&-I;let valid=true;
        for(let S=J;S;S&=S-1)if(!sel.has((x^i)|(S&-S))){valid=false;break;}
        if(valid){rej++;break;}
      }
    }
  }
  assert(BigInt(u)*rej>=claims);
  const rawUpper=BigInt(A.length)*C(v,r+1)-BigInt(upper.size)*C(v-1,r);
  return {score:lowerChange+cross-rej+rawUpper,high,rej,claims};
}
let optEdits=0,edited=0,high=0,doubleStar=0,zeroEdits=0,extremeZero=0,positiveOff=0;
for(let n=2;n<=5;n++){
  const [max]=opt(n);
  for(let t=1;t<n;t++)for(let p=0;p<2<<n;p++){
    if(p>>t&1||!(p>>(t-1)&1)||!(p>>(t+1)&1)||(t>=2&&(p>>(t-2)&1)))continue;
    let r=0;while(t+1+r<n&&(p>>(t+2+r)&1))r++;
    const f=makeFaceFixture(n,p,t),{rank}=f,{tab}=f.allScores(),base=tab[0];
    for(let m=0;m<tab.length;m++){
      const A=rank.filter((x,j)=>m>>j&1),a=raw(n,t,r,A);
      assert.equal(a.score,BigInt(tab[m]-base));
      assert.equal(tab[m],f.literal(BigInt(m)));edited++;
      if(a.high)high++;if(a.claims>a.rej)doubleStar++;
      if(r===0){zeroEdits++;if(t===1||t===n-1){assert.equal(a.score,A.length>=2?-1n:0n);extremeZero++;}}
      if(BigInt(base)===max){optEdits++;assert(a.score<=0n);}
      else if(a.score>0n)positiveOff++;
    }
  }
}
let seed=446717,large=0,largeHigh=0,largestFamily=0;
for(let n=6;n<=11;n++){
  const [max,G]=opt(n);const seen=new Set();
  for(const g0 of G)for(const g of [g0,g0.map(([a,b])=>[n-b,n-a]).reverse()]){
    let p=0;
    for(const [a,b] of g)for(let j=a;j<=b;j++)p|=1<<j;
    for(let j=0;j+1<g.length;j++){
      const [a,b]=g[j],[c,d]=g[j+1];
      if(c!==b+2||a!==b)continue;
      const t=b+1,r=d-c,key=p+':'+t;if(seen.has(key))continue;seen.add(key);
      const fs=makeFaceFixture(n,p,t),{rank}=fs;assert.equal(BigInt(fs.literal(0n)),max);
      for(let k=0;k<=32;k++){
        const den=k===32?100:3*k, A=[];let m=0n;
        for(let j=0;j<rank.length;j++){
          seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;
          if((seed>>>0)%100<den){A.push(rank[j]);m|=1n<<BigInt(j);}
        }
        const s=raw(n,t,r,A);assert(s.score<=0n);assert.equal(s.score,BigInt(fs.literal(m))-max);
        large++;if(s.high)largeHigh++;largestFamily=Math.max(largestFamily,A.length);
      }
    }
  }
}
console.log('literal singleton-bridge arbitrary-family checks',JSON.stringify({edited,optEdits,high,doubleStar,zeroEdits,extremeZero,positiveOff,large,largeHigh,largestFamily}));
