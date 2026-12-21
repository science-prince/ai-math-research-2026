
// Exact score replay for small cofactor-instance masks. No dependency.
// node verify-quantitative.js
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const assert=(s)=>{if(!s)throw Error('failed exact replay')};
const pc=x=>{let y=0;for(;x;x&=x-1)y++;return y};
const choose=(a,b)=>{if(b<0||b>a)return 0;b=Math.min(b,a-b);let z=1;for(let k=1;k<=b;k++)z=z*(a+1-k)/k;return z};
const active=(lo,hi)=>hi<lo ? 0 : (2<<hi)-(1<<lo);
function makeScore(d,B) {
  const n=1<<d, F=[], pick=new Map();
  for(let v=0;v<n;v++)for(let u=v;;u=(u-1)&v){
    pick.set(n*v+u,F.length);F.push({u,v,rows:[],up:[]});if(!u)break;
  }
  for(const f of F){
    for(let j=0;j<n;j++)if(!(f.u&~j)&&!(j&~f.v))f.rows.push(j);
    for(let j=0;j<d;j++){const x=1<<j;
      if(f.u&x)f.up.push(pick.get(n*f.v+f.u-x));
      if(!(f.v&x))f.up.push(pick.get(n*(f.v+x)+f.u));
    }
  }
  const M=new Uint16Array(F.length), counts=new Uint32Array(B+1);
  const lookup=Array.from({length:1<<(B+1)},(_,x)=>{
    const q=[];
    for(let e=x&~(x>>1);e;e&=e-1){
      const b=31-Math.clz32(e&-e);let a=b;
      while(a>0&&(x&(1<<(a-1))))--a;
      q.push([b,active(a,b),choose(b,a)]);
    }
    return q;
  });
  return rows=>{
    counts.fill(0);
    for(let i=0;i<F.length;i++){let x=(1<<(B+1))-1;for(const j of F[i].rows)x&=rows[j];M[i]=x;}
    for(let i=0;i<F.length;i++)for(const [b,mask,w] of lookup[M[i]]){
      let good=true;for(const j of F[i].up)if((M[j]&mask)===mask){good=false;break;}
      if(good)counts[b]+=w;
    }
    return Array.from(counts);
  };
}

const C=(n,k)=>{
  if(k<0||BigInt(k)>n)return 0n;
  let v=1n;for(let i=1;i<=k;i++)v=v*(n+1n-BigInt(i))/BigInt(i);return v;
};
const peak=b=>C(BigInt(b),b>>1);
const pow2=n=>1n<<BigInt(n);
const three=d=>3n**BigInt(d);
let checked=0, checkedScalars=0, b0=0, late=0, rank0=0, odd=0, lateAux=0, st=20261221;
const cache=new Map();
const scalarTop=(b,c,r,a)=>{
  let z=a+r<=c?C(BigInt(b),a):0n;
  if(c<=b)z+=C(BigInt(b),Math.max(a,c));
  for(let h=1;h<r;h++)if(a+h<=c)z+=C(BigInt(r),h)*C(BigInt(b),c-h);
  return z;
};
for(let d=1;d<=12;d++)for(let B=0;B<=55;B++){
  const Q=pow2(4*d+4);
  for(let r=0;r<=Math.min(d,B);r++)for(const c of new Set([B>>1,(B+1)>>1])){
    const b=B-r, best=C(BigInt(B),c);
    for(let a=0;a<=b;a++){
      if(r===0 ? (a===B>>1||a===(B+1)>>1) : a===Math.max(0,c-r)) continue;
      const lost=best-(r===0?C(BigInt(B),a):scalarTop(b,c,r,a));
      assert(lost>0n && lost*Q*BigInt(b+1)>=peak(b));
      checkedScalars++; if(r>c+1||b<c-1)++lateAux;
    }
  }
}
function start(mask,b){if(!(mask&(1<<b)))return -1;let k=b;while(k&&(mask&(1<<(k-1))))--k;return k;}
function checkEdit(d,B,A) {
  const only=B>>1, other=(B+1)>>1, start0=start(A[0],B);
  const c=start0===only||start0===other ? start0 : only;
  let j=-1, r=-1;
  if(start0!==only&&start0!==other){j=0;r=0;}
  else for(let s=1;s<=Math.min(d,B)&&j<0;s++)
    for(let k=0;k<A.length;k++)if(pc(k)===s&&start(A[k],B-s)!==Math.max(0,c-s)){j=k;r=s;break;}
  if(j<0)return;
  if(r===0)rank0++;
  const b=B-r, key=[d,B].join(':');
  const sc=cache.get(key)||makeScore(d,B);
  cache.set(key,sc);
  const A0=A.slice();A0[j]=active(Math.max(0,c-r),b);
  const pre=sc(A),post=sc(A0);
  assert(eq(pre.slice(b+1),post.slice(b+1)));
  const gain=BigInt(post[b]-pre[b]), Q=pow2(4*d+4), J=three(d);
  assert(gain*Q*BigInt(b+1)>=peak(b));
  const m=8n*J*Q*BigInt(B+1)**2n;
  const literalGain=gain*C(m,b), K=C(m,b)*peak(b);
  let below=0n;
  for(let k=0;k<b;k++)below+=BigInt(pre[k]-post[k])*C(m,k);
  const den=m-BigInt(b)+1n;
  if(!b){assert(!below);++b0;}
  else assert(below*den<=2n*J*BigInt((b+1)>>1)*K);
  assert(literalGain>below);
  if(b<c-1||r>c+1)late++;
  if(B%2)odd++;
  checked++;
}
function rand(){st=(1664525*st+1013904223)>>>0;return st;}
for(let id=0;id<4096;id++){
  // d=3, B=2, unpruned 12 bits of allowed weights.
  let bits=id;
  const d=3,B=2,n=1<<d,A=[];
  for(let j=0;j<n;j++){const k=Math.max(0,B-pc(j)+1);A.push(bits&((1<<k)-1));bits>>=k;}
  checkEdit(d,B,A);
}
for(let d=1;d<=6;d++)for(let B=0;B<=10;B++)for(let r=0;r<=Math.min(B,d);r++)
  for(const c of new Set([B>>1,(B+1)>>1]))for(let sample=0;sample<4;sample++){
    const A=Array.from({length:1<<d},(_,e)=>{
      const h=pc(e),t=B-h;if(t<0)return 0;
      if(h<r){const k=Math.max(0,c-h-1);return active(Math.max(0,c-h),t)|(rand()&((1<<k)-1));}
      return rand()&((2<<t)-1);
    });
    // Ensure chosen rank has an absent endpoint or another defect.
    const k=(1<<r)-1;A[k]&=~(1<<(B-r));
    checkEdit(d,B,A);
  }
console.log('strict pointwise coefficient checks',checkedScalars,'outside old band',lateAux);
console.log('literal row edits',checked,'zero-endpoint',b0,'rank-zero',rank0,'odd-cap',odd,'outside old band',late);
for(let d=1;d<=128;d++){
  const J=three(d), Q=pow2(4*d+4), D=d+2, t0=16*D*D, B0=pow2(t0), m0=pow2(36*D*D);
  const p=2*(d+1)*D;
  assert(B0>=BigInt(8*(d+1)) && B0>=BigInt(4*d+8));
  assert(8n*J*Q*(B0+1n)**2n<=m0);
  assert(8n*BigInt(d)*J*pow2(2*D*D)<=B0);
  assert(B0/16n>=BigInt(2*D*D+2*d+5));
  assert(B0/8n>BigInt(2*d+1+p*(t0+1)));
  assert(2*(2*d+1+p*(t0+1))>=2*d+1+p*(t0+2));
  const H=pow2(3*D),lam=2n*BigInt(d)*3n**BigInt(d-1);
  const S=3n*H+2n,E=3n*S*S*H*H;
  assert(H>=BigInt(d+3) && H*H>=2n*lam+4n);
  assert(B0>=8n*J*E && B0>=2n*lam && B0>=2n*H && B0>=36864n*J+1n);
  assert(m0/3n>=B0);
}
console.log('explicit large-cap/base/central threshold exponent checks: d=1..128');
