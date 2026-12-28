'use strict';
// Exact integer gap and cofactor reconstruction. A face is enumerated by fixed-mask
// and target bits; obstruction to every immediate extension is checked explicitly.
const assert=require('node:assert/strict');
function bit(x){return 1n<<BigInt(x);}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function binom(n,k){let r=1;for(let j=1;j<=k;j++)r=r*(n-j+1)/j;return r;}
function nz(x){let r=0;while(x){x&=x-1;r++;}return r;}
let st=0x874ab991;
function random(){st^=st<<13;st^=st>>>17;st^=st<<5;return st>>>0;}
const eng=[];
for(let n=0;n<=7;n++){
  const size=1<<n, whole=bit(size)-1n, ds=Array.from({length:n+1},(_,s)=>(1<<s)*binom(n,s));
  const den=ds.reduce((x,y)=>x*y/gcd(x,y),1);
  const tbl=Array.from({length:size},()=>Array(size)), faces=[];
  for(let fixed=0;fixed<size;fixed++)for(let target=fixed;;target=(target-1)&fixed){
    let verts=0n;
    for(let x=0;x<size;x++)if((x&fixed)===target)verts|=bit(x);
    const q={verts,wt:den/ds[nz(fixed)],fixed,target,parents:[]};
    faces.push(q);tbl[fixed][target]=q;
    if(target===0)break;
  }
  for(const q of faces)for(let j=0;j<n;j++)if(q.fixed&(1<<j)){
    const keep=size-1-(1<<j);
    q.parents.push(tbl[q.fixed&keep][q.target&keep].verts);
  }
  const parity=Array.from({length:size},(_,x)=>x).filter(x=>nz(x)%2===0).reduce((m,x)=>m|bit(x),0n);
  const map=new Map();
  function evalH(h,cache=n<=4){
    if(cache&&map.has(h))return map.get(h);
    const p=faces.filter(q=>(q.verts&h)===0n&&q.parents.every(v=>(v&h)!==0n));
    const w=p.reduce((sum,q)=>sum+q.wt,0);
    const r={p,w,def:den-2*w};
    if(cache)map.set(h,r);
    return r;
  }
  function split(h,i){
    const left=Array(2).fill(0n), low=(1<<i)-1;
    for(let x=0;x<size;x++)if((h&bit(x))!==0n){
      const a=(x>>i)&1, tail=((x>>(i+1))<<i)|(x&low);
      left[a]|=bit(tail);
    }
    return left;
  }
  const plus=new Set();
  for(let x=0;x<size;x++)plus.add((parity&bit(x))===0n?parity|bit(x):(parity^whole)|bit(x));
  eng.push({den,size,whole,parity,plus,evalH,split});
}
const directEqual=[],directMin=[];
function audit(n,h,checkCofactor=true){
  const E=eng[n], result=E.evalH(h), g=result.def;
  if(h===0n){assert.equal(result.p.length,1);return null;}
  assert(g>=0,'half-Lubell');
  const minimum=g>0&&g*(1<<(n-1))===E.den;
  if(g>0)assert(g*(1<<(n-1))>=E.den,'strict gap');
  if(checkCofactor){
    const K=eng[n-1];
    let sum=0;
    for(let i=0;i<n;i++){
      const [h0,h1]=E.split(h,i);
      if(h0===0n||h1===0n)continue;
      const u=K.evalH(h0),v=K.evalH(h1);
      const overlap0=u.p.filter(q=>(q.verts&h1)===0n).reduce((w,q)=>w+q.wt,0);
      const overlap1=v.p.filter(q=>(q.verts&h0)===0n).reduce((w,q)=>w+q.wt,0);
      const add=K.den-u.w-v.w+overlap0+overlap1;
      assert(add>=0,'negative conditional deficit');
      if(n>=4&&minimum){
        assert.equal(add*(1<<(n-1)),K.den,'conditional shortfall');
        assert.equal((u.def===0?1:0)+(v.def===0?1:0),1,'not exactly one zero-deficit side');
        assert.equal(overlap0+overlap1,0,'unexpected shared prime face');
      }
      sum+=add;
    }
    assert.equal(g*n*K.den,E.den*sum,'cofactor recurrence');
  }
  if(n>=5&&minimum)assert(E.plus.has(h),'sharp gap outside parity plus one');
  return {equal:g===0,minimum};
}
for(let n=1;n<=4;n++){
  const E=eng[n], z=[], m=[];
  for(let h=0n;h<=E.whole;h++){
    const r=audit(n,h);
    if(r?.equal)z.push(h);
    if(r?.minimum)m.push(h);
  }
  for(const h of E.plus)assert(m.includes(h));
  directEqual[n]=z;directMin[n]=m;
  console.log(JSON.stringify({n,tables:Number(E.whole+1n),equal:z.length,min:m.length,
    parityPlus:m.filter(h=>E.plus.has(h)).length,nonParityPlus:m.filter(h=>!E.plus.has(h)).length}));
}
{
  const examined=new Set(),min=new Set();
  const lower=eng[4], upper=eng[5];
  for(const z of directEqual[4])for(const m of directMin[4])for(const [a,b] of [[z,m],[m,z]]){
    const h=a|(b<<BigInt(lower.size));
    assert(!examined.has(h),'cofactor catalog not unique');
    examined.add(h);
    if(audit(5,h).minimum)min.add(h);
  }
  assert.equal(examined.size,1664);assert.equal(min.size,32);
  assert.deepEqual(min,upper.plus);
  console.log(JSON.stringify({n:5,necessaryCofactorPairs:examined.size,sharpGap:min.size,parityPlus:min.size}));
}
for(let n=5;n<=7;n++){
  const E=eng[n], sample=new Set(E.plus);
  sample.add(E.parity);sample.add(E.parity^E.whole);sample.add(E.whole);
  for(let i=0;i<E.size;i++){sample.add(bit(i));sample.add(bit(i)|bit(i^(E.size-1)));sample.add(E.parity^bit(i));sample.add(E.parity^E.whole^bit(i));}
  for(let j=0;j<160;j++){
    let h=0n;
    for(let x=0;x<E.size;x++)if(random()%164<(j+1))h|=bit(x);
    if(h!==0n)sample.add(h);
  }
  let eq=0,mn=0;
  for(const h of sample){const r=audit(n,h);eq+=Number(r.equal);mn+=Number(r.minimum);}
  assert.equal(mn,E.size);
  console.log(JSON.stringify({n,samples:sample.size,equalities:eq,sharpGap:mn}));
}
console.log('HALF_LUBELL_SHARP_GAP_REPLAY_PASS');
