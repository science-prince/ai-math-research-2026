'use strict';
const assert=require('node:assert/strict'),lim=108;
const C=Array.from({length:lim+1},()=>[]);
for(let i=0;i<=lim;i++){
  C[i][0]=C[i][i]=1n;
  for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
}
const cost=(n,a,b)=>C[n][b]*C[b][a];
function runs(mask,n){
  const g=[];
  for(let j=0;j<=n;j++)if(mask>>j&1){
    const a=j;while(j<n&&(mask>>(j+1)&1))j++;
    g.push([a,j]);
  }return g;
}
function direct(n,trace){
  const D=[],P=[];
  for(let k=0;k<=n;k++){
    D[k]=k?D[k-1]:0n;if(trace)P[k]=[-1];
    for(let a=0;a<=k;a++){
      const v=cost(n,a,k)+(a>=2?D[a-2]:0n);
      if(v>D[k]){D[k]=v;if(trace)P[k]=[a];}
      else if(trace&&v===D[k])P[k].push(a);
    }
  }
  function all(k){
    if(k<0)return [[]];
    return P[k].flatMap(a=>a<0?all(k-1):all(a-2).map(g=>[...g,[a,k]]));
  }
  return [D[n],trace?all(n):null];
}
function literal(n,g){return g.reduce((s,[a,b])=>s+cost(n,a,b),0n);}
function tail(n,k){
  if(k<0)return [0n,[]];
  const a=Math.ceil(k/2),[v,g]=tail(n,a-2);
  return [v+C[n][k]*C[k][Math.floor(k/2)],[...g,[a,k]]];
}
function closed(n){
  const w=Math.floor(n/3),a=Math.floor((n+1)/3),c=Math.floor((n+2)/3),b=a+w;
  assert.equal(a+w+c,n);
  const [lv,lg]=tail(n,a-2),[rv,rg]=tail(n,c-2);
  const g=[...lg,[a,b],...rg.map(([x,y])=>[n-y,n-x]).reverse()];
  return [lv+cost(n,a,b)+rv,g];
}
function key(g){return JSON.stringify(g);}
function allTails(k){
  if(k<0)return [[]];if(k===0)return [[[0,0]]];if(k===1)return [[[0,1]],[[1,1]]];
  const a=Math.ceil(k/2);return allTails(a-2).map(g=>[...g,[a,k]]);
}
function allClosed(n){
  const w=Math.floor(n/3),a=Math.floor((n+1)/3),c=Math.floor((n+2)/3),ret=new Set();
  for(const [x,y] of [[a,c],[c,a]])for(const L of allTails(x-2))for(const R of allTails(y-2))
    ret.add(key([...L,[x,x+w],...R.map(([a,b])=>[n-b,n-a]).reverse()]));
  return [...ret].sort();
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
    const obj={need,parents,L,U,a,b};bases.push(obj);all.push(obj);
  }
  const grouped=bases.map(({need,parents,L,U,a,b})=>[need,parents.filter(k=>all[k]!==null).map(k=>all[k].need),L,U,a,b]);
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
  function literalFaces(mask) {
    return grouped.filter(([need,parents])=>(need&mask)===need&&parents.every(p=>(p&mask)!==p));
  }
  return {rank,literal,allScores,literalFaces};
}

function exactTrigger(u,v,l,r){
  const d=C[v-1][r],a=C[u-1][l];let b=0n;for(let i=0;i<=l;i++)b+=C[u-1][i];
  const q=BigInt((v-r)*(r+1)),s=BigInt(v)*d;
  return BigInt(u*(u+1))*(a*q+b*s)<=q*s;
}
let widthTwo=0,eligible=0;
const residual=new Map();
for(let n=3;n<=lim;n++)for(const g of direct(n,true)[1])for(let j=0;j+1<g.length;j++){
  const [a,b]=g[j],[c,d]=g[j+1];assert.equal(c,b+2);
  const [l,r]=[b-a,d-c];let u=b+1,v=n-u,g0=g;
  if(Math.min(l,r)!==2)continue;
  const lo=Math.min(l,r),hi=Math.max(l,r);
  if(l>r){[u,v]=[v,u];g0=g.map(([a,b])=>[n-b,n-a]).reverse();}
  assert(u===5||u===6);assert(hi===u||hi===u+1);widthTwo++;
  if(exactTrigger(u,v,lo,hi)){eligible++;continue;}
  const key=[n,u,v,2,hi].join(':');
  if(!residual.has(key))residual.set(key,key+":"+JSON.stringify(g0));
}
assert.equal(residual.size,32);
console.log('exact width-two profile reduction',JSON.stringify({lim,widthTwo,eligible,distinctInconclusive:residual.size}));
console.log('oriented n:u:v:l:r:runs',JSON.stringify([...residual.values()]));
let seed=9357503;
function fixture(n,u,l,r,opts){
  const v=n-u,d=C[v-1][r],b=u+r+1;
  let p=0;for(let k=u-l-1;k<=b;k++)if(k!==u)p|=1<<k;
  const f=makeFaceFixture(n,p,u);
  const local=new Set([0n,(1n<<BigInt(f.rank.length))-1n]);
  for(let k=1;k<=opts;k++){
    let mask=0n,den=k<=20?k*5:k%100;
    for(let j=0;j<f.rank.length;j++){
      seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;
      if((seed>>>0)%100<den)mask|=1n<<BigInt(j);
    }
    local.add(mask);
  }
  let star=0n;const anchor=(1<<(u-1))-1;
  for(let i=0;i<f.rank.length;i++)if((f.rank[i]&anchor)===anchor)star|=1n<<BigInt(i);
  local.add(star);
  return [...local].map(m=>{
    const A=f.rank.filter((_,i)=>m>>BigInt(i)&1n),sel=new Set(A),up=new Map(),low=new Map();
    for(const X of A)for(let i=0;i<n;i++){
      const H=X^(1<<i),g=(X>>i&1)?low:up;g.set(H,(g.get(H)||0)+1);
    }
    let D=0,marks=0,M0=0,fullStars=0,prod=0,Ssum=0n;
    for(const h of up.values()){D+=u+1-h;marks+=h*(u+1-h);}
    for(const h of low.values())if(h>=r+2)fullStars+=Number(C[h][r+2]);
    for(let j=0;j<=l;j++)Ssum+=C[u-1][j];
    for(const X of A)for(let I=X;I;I=(I-1)&X)if(pop(I)===l+1){
      let live=false;
      for(let j=0;j<n&&!live;j++)if(!(X>>j&1)){
        let ok=true;
        for(let T=I;T;T&=T-1)if(!sel.has((X^(T&-T))|(1<<j))){ok=false;break;}
        if(ok)live=true;
      }
      if(!live)M0++;
    }
    assert(BigInt(v*M0)<=BigInt(u*D)*C[u-1][l]);
    let Ptop=0,Pshort=0;
    for(const [_,_p,L,U,a,h] of f.literalFaces(m))if(a<u&&u<h){
      if(h===b)Ptop++;else Pshort++;
    }
    assert(Ptop<=fullStars);
    assert(BigInt(Pshort*(v-r)*(r+1))<=BigInt(marks)*Ssum*d);
    const K=Math.max(1,...up.values()),P=Math.min(l+1,K-1),lower=Math.max(0,...low.values());
    assert(BigInt(Pshort)<=2n*d*BigInt(A.length*P));
    const oneCap=v*(r+1-K)>=(1+2*P)*K*(r+1);
    if(exactTrigger(u,v,l,r)||oneCap)assert(f.literal(m)<=f.literal(0n));
    return [Ptop,Pshort,M0,D,oneCap,lower];
  });
}
let rows=0,top=0,short=0,edges=0,deficient=0,oneCap=0,largeLower=0;
const fixtures=[[6,1,0,2],[8,2,1,3],[9,3,1,3],[10,3,2,3],[11,3,2,4],[12,4,2,4],[12,2,1,5]];
for(const [n,u,l,r] of fixtures)for(const [T,S,M,D,K,H] of fixture(n,u,l,r,20)){
  rows++;top+=T;short+=S;edges+=M;deficient+=D;if(K){oneCap++;largeLower=Math.max(largeLower,H);}
}
console.log('literal mark and simplex fixture replay',JSON.stringify({dimensions:fixtures.length,rows,top,short,edges,deficient,oneCap,largeLower}));
