'use strict';
const assert=require('node:assert/strict');
function C(n,k){if(k<0||k>n)return 0n;let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-j+1)/BigInt(j);return a;}
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
function add([a,b],[c,d]){const e=a*d+b*c,f=b*d,g=gcd(e,f);return [e/g,f/g];}
const le=([a,b],[c,d])=>a*d<=b*c;
function Y(K,pl=K-1,ql=K-1) {
  let y=[0n,1n];
  for(let p=1;p<=Math.min(pl,K-1);p++)for(let q=1;q<=Math.min(ql,K-1);q++){
    y=add(y,[BigInt(K-1)*C(K-2,p-1)*C(K-2,q-1),BigInt(p*q)*C(p+q,p)]);
  }
  return y;
}
for(let k=2;k<=40;k++){
  const y=Y(k),x=[C(2*k-1,k),BigInt(k*(k+1))],z=[2n*C(2*k+1,k+1),BigInt(k*(k+2))];
  assert(le(y,z));
  if(k>=8)assert(le(y,[2n*x[0],x[1]]));
  if(k>=10)assert(le(y,x));
  if(k<40)assert(le(Y(k+1),[BigInt(9*k)*y[0],BigInt(4*(k-1))*y[1]]));
  if([2,3,4,5,6,8,10,40].includes(k))console.log('BOUND',k,y.map(String).join('/'));
}
function grouped(n,R,A){
  const groups=A.filter(a=>a.g>0), t=groups.reduce((s,h)=>s+h.g*h.quota,0);
  assert.equal(groups.reduce((s,h)=>s+h.g*h.s,0),n);
  const inF=Array.from({length:n+1},(_,k)=>R.some(([l,h])=>l<=k&&k<=h));
  assert(!inF[t]);
  const bad=[0];for(let k=0;k<=n;k++)bad.push(bad[k]+Number(!inF[k]&&k!==t));
  for(const g of groups){
    g.types=[];g.by=new Map();for(let a=0;a<=g.s;a++)for(let f=0;f<=g.s-a;f++){
      const z=g.s-a-f,mode={a,f,z,W:C(g.s,a)*C(g.s-a,f),i:g.types.length};
      g.by.set(a*(g.s+1)+f,mode.i);g.types.push(mode);
    }
    g.hist=new Array(g.types.length).fill(0);
  }
  function isImp(lo,hi){
    if(bad[hi+1]!==bad[lo])return false;
    if(lo>t||t>hi)return true;
    for(const g of groups)for(const a of g.types)if(g.hist[a.i]){
      const low=Math.max(a.a,t-(hi-a.a-a.f));
      const high=Math.min(a.a+a.f,t-(lo-a.a));
      if(low!==g.quota||high!==g.quota)return false;
    }
    return true;
  }
  function isPrime(lo,hi){
    for(const g of groups)for(const a of g.types)if(g.hist[a.i]){
      if(a.a){
        const j=g.by.get((a.a-1)*(g.s+1)+(a.f+1));
        g.hist[a.i]--;g.hist[j]++; const ok=isImp(lo-1,hi);g.hist[j]--;g.hist[a.i]++;
        if(ok)return false;
      }
      if(a.z){
        const j=g.by.get(a.a*(g.s+1)+(a.f+1));
        g.hist[a.i]--;g.hist[j]++;const ok=isImp(lo,hi+1);g.hist[j]--;g.hist[a.i]++;
        if(ok)return false;
      }
    }
    return true;
  }
  let cnt=0n,cross=0n,crossPrime=0n,tested=0;
  function visit(c,lo,hi,W){
    if(c===groups.length){
      tested++;
      if(isImp(lo,hi)){
        const isCross=lo<t&&t<hi;
        if(isCross)cross+=W;
        if(isPrime(lo,hi)){cnt+=W;if(isCross)crossPrime+=W;}
      }
      return;
    }
    const G=groups[c];
    function hist(i,g,a,b,w){
      if(i===G.types.length){if(g===0)visit(c+1,a,b,w);return;}
      const v=G.types[i];
      for(let j=0;j<=g;j++){
        G.hist[i]=j;
        hist(i+1,g-j,a+j*v.a,b+j*(v.a+v.f),w*C(g,j)*v.W**BigInt(j));
      }
    }
    hist(0,G.g,lo,hi,W);
  }
  visit(0,0,0,1n);
  return {cnt,cross,crossPrime,tested};
}
function direct(n,R,t,quota){
  const N=1<<n,A=Array.from({length:N},(_,x)=>{
    let weight=0,z=x;while(z){z&=z-1;weight++;}
    return R.some(([l,h])=>l<=weight&&weight<=h)||(weight===t&&quota(x));
  });
  const opt=Array.from({length:N},()=>new Int8Array(N));
  for(let m=0;m<N;m++)for(let x=m;;x=(x-1)&m){
    let good=true,free=(N-1)^m;
    for(let z=free;;z=(z-1)&free){if(!A[x|z]){good=false;break;}if(z===0)break;}
    opt[m][x]=good;if(x===0)break;
  }
  let cnt=0n;
  for(let m=0;m<N;m++)for(let x=m;;x=(x-1)&m){
    if(opt[m][x]){
      let maximal=true;
      for(let i=0;i<n;i++)if((m&(1<<i))&&opt[m^(1<<i)][x&~(1<<i)]){maximal=false;break;}
      if(maximal)cnt++;
    }
    if(x===0)break;
  }
  return cnt;
}
for(const [n,k,R] of [[6,2,[[0,1],[3,5]]],[9,3,[[1,2],[4,6],[8,8]]],[18,5,[[0,0],[2,4],[6,12],[14,16],[18,18]]]]){
  const l=R.find(([,b])=>b===k-1),r=R.find(([a])=>a===k+1);
  const ell=l[1]-l[0],rr=r[1]-r[0],c=C(k-1,ell),d=C(n-k-1,rr);
  const G=grouped(n,R,[{s:3,g:k,quota:1},{s:n-3*k,g:1,quota:0}]);
  if(n<=9)assert.equal(G.cnt,direct(n,R,k,x=>{
    for(let j=0;j<k;j++){const z=(x>>(3*j))&7;if(![1,2,4].includes(z))return false;}
    return (x>>(3*k))===0;
  }));
  const T=3n**BigInt(k),E=BigInt(k)*T, s=Y(3,ell+1,rr+1);
  assert(le([G.cross,1n],[2n*E*s[0],2n*s[1]]));
  const base=R.reduce((u,[a,b])=>u+C(n,a)*C(n-a,b-a),0n);
  const up=T*(C(k,ell+1)+C(n-k,rr+1));
  const v=2n*E*s[0],w=2n*s[1];
  assert(le([(G.cnt-base)*3n*w,1n],[up*3n*w-T*(BigInt(k)*c+BigInt(n-k)*d)*w+v*3n,1n]));
  if(n===18){
    assert.equal(base,17189858n);
    assert.equal(G.cross,1620n);assert.equal(G.crossPrime,405n);
    assert(G.cnt<base);
  }
  console.log(JSON.stringify({n,k,ell,rr,catalog:G.tested,base:String(base),total:String(G.cnt),delta:String(G.cnt-base),size:String(T),edges:String(E),triangleCount:String(BigInt(k)*T/3n),cross:String(G.cross),crossPrime:String(G.crossPrime)}));
}
console.log('HIGHER_JOHNSON_DEGREE_BRIDGE_REPLAY_PASS');
