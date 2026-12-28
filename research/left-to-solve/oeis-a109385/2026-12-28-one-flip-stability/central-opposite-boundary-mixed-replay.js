'use strict';
const assert = require('node:assert/strict');
const fac = [1n];
for(let n=1;n<=384;n++) fac[n]=fac[n-1]*BigInt(n);
const W=(n,l,h)=>fac[n]/(fac[l]*fac[h-l]*fac[n-h]);
const choose=(n,k)=>fac[n]/(fac[k]*fac[n-k]);
const B=(n,k)=>k<0 ? 0n : choose(n,k)*choose(k,k>>1)+B(n,Math.ceil(k/2)-2);
function symmetricByIntervals(n) {
  const dp=[0n,1n];
  for(let h=1;h<=n;h++) {
    let z=dp[h];
    for(let l=0;l<=h;l++) {
      const x=W(n,l,h)+dp[Math.max(0,l-1)];
      if(x>z) z=x;
    }
    dp[h+1]=z;
  }
  return dp[n+1];
}
let seed=0x5d39ab16;
const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
function cube(n) {
  const N=1<<n, full=N-1, pc=new Uint8Array(N), tri=new Uint32Array(N);
  const layers=Array.from({length:n+1},()=>[]);
  for(let x=0;x<N;x++) {
    if(x){pc[x]=pc[x&(x-1)]+1;tri[x]=tri[x&(x-1)]+3**(31-Math.clz32(x&-x));}
    layers[pc[x]].push(x);
  }
  const faces=[];
  for(let u=0;u<N;u++) for(let s=full^u;;s=(s-1)&(full^u)) {
    const v=u|s, idx=tri[u]+2*tri[s], vertices=[], parents=[];
    for(let q=s;;q=(q-1)&s){vertices.push(u|q);if(!q)break;}
    for(let x=u;x;x&=x-1) parents.push(idx+tri[x&-x]);
    for(let x=full^v;x;x&=x-1) parents.push(idx+2*tri[x&-x]);
    faces.push({u,v,idx,vertices,parents});
    if(!s)break;
  }
  function primes(F) {
    const yes=new Uint8Array(3**n);
    for(const x of faces) yes[x.idx]=x.vertices.every(v=>F[v]);
    return faces.filter(x=>yes[x.idx]&&!x.parents.some(y=>yes[y]));
  }
  function endpointPair(F,lo,hi) {
    const L=layers[lo].filter(x=>F[x]);
    const U=layers[hi].filter(x=>F[x]);
    const P=L.concat(layers[lo+1].filter(x=>L.every(y=>(x&y)!==y)));
    const Q=U.concat(layers[hi-1].filter(x=>U.every(y=>(x&y)!==x)));
    const ids=new Set();
    for(const x of P) for(const y of Q) if((x&y)===x) ids.add(tri[x]+2*tri[x^y]);
    return ids;
  }
  function endpointBand(lo,hi,bits,mode) {
    const f=new Uint8Array(N);
    for(let i=lo+1;i<hi;i++) for(const x of layers[i]) f[x]=1;
    const end=layers[lo].concat(layers[hi]);
    end.forEach((x,i)=>{f[x]=mode<0?((bits>>i)&1):mode===0?0:mode===1?1:
      mode===2?(i<layers[lo].length?1:0):mode===3?(i>=layers[lo].length?1:0):
      ((rand()>>>24)<[0,0,0,0,13,64,128,192,243][mode]?1:0);});
    return f;
  }
  return {N,pc,layers,primes,endpointPair,endpointBand};
}
let literalCases=0,literalPrimes=0,chainPairs=0;
for(let n=1;n<=6;n++) {
  const C=cube(n);
  let cases=0, ps=0, max=0;
  for(let lo=0;lo<n;lo++) for(let hi=lo+1;hi<=n;hi++) {
    let maxMass=0n;
    for(const l of [lo,lo+1]) for(const h of [hi-1,hi]) if(l<=h)
      if(W(n,l,h)>maxMass) maxMass=W(n,l,h);
    const check=F=>{
      const ps0=C.primes(F),exact=C.endpointPair(F,lo,hi);
      assert.equal(ps0.length,exact.size);
      let weight=0n;
      for(const p of ps0) {
        assert(exact.delete(p.idx));
        const l=C.pc[p.u],h=C.pc[p.v];
        weight+=fac[l]*fac[h-l]*fac[n-h];
      }
      assert.equal(exact.size,0);
      assert(weight<=fac[n]);
      assert(BigInt(ps0.length)<=maxMass);
      ++cases;ps+=ps0.length;max=Math.max(max,ps0.length);chainPairs+=ps0.length;
    };
    const e=C.layers[lo].length+C.layers[hi].length;
    if(n<=4 || e<=9) {
      for(let m=0;m<1<<e;m++) check(C.endpointBand(lo,hi,m,-1));
    } else {
      for(let i=0;i<4;i++) check(C.endpointBand(lo,hi,0,i));
      for(let i=0;i<200;i++) check(C.endpointBand(lo,hi,0,4+(i%5)));
    }
  }
  literalCases+=cases; literalPrimes+=ps;
  console.log('literal n='+n+' cases='+cases+' exactPrimes='+ps+' largestScore='+max);
}
let balancedCases=0,balancedPrimes=0;
for(let n=3;n<=8;n++) {
  const C=cube(n),w=Math.floor(n/3),a=Math.floor((n+1)/3),c=Math.floor((n+2)/3),b=n-c;
  const S=symmetricByIntervals(n);
  assert.equal(S,W(n,a,b)+B(n,a-2)+B(n,c-2));
  let cases=0, scores=0, largest=0;
  for(const aa of new Set([a,c])) {
    const bb=aa+w,cc=n-bb;
    for(const lo of [aa-1,aa]) for(const hi of [bb,bb+1]) {
      const e=C.layers[lo].length+C.layers[hi].length;
      for(let t=0;t<(n<=4?1<<e:96);t++) {
        const F=C.endpointBand(lo,hi,t,n<=4?-1:(t<4?t:4+t%5)), C0=F.slice();
        const L0=new Uint8Array(C.N), R0=new Uint8Array(C.N);
        for(let x=0;x<C.N;x++) {
          const k=C.pc[x];
          if(k<=lo-2){L0[x]=(rand()>>>29)<(t%8);F[x]=L0[x];}
          if(k>=hi+2){R0[x]=(rand()>>>29)<(t%8);F[x]=R0[x];}
        }
        const central=C.primes(C0).length, down=C.primes(L0).length, up=C.primes(R0).length;
        const z=C.primes(F).length;
        assert.equal(z,central+down+up);
        assert(BigInt(central)<=W(n,aa,bb));
        assert(BigInt(down)<=B(n,aa-2));assert(BigInt(up)<=B(n,cc-2));
        assert(BigInt(z)<=S);
        ++cases;scores+=z;largest=Math.max(largest,z);
      }
    }
  }
  balancedCases+=cases;balancedPrimes+=scores;
  console.log('balanced n='+n+' cases='+cases+' exactPrimes='+scores+' largestObserved='+largest+' optimum='+S);
}
let shapes=0,dpChecks=0;
for(let n=3;n<=384;n++){
  const w=Math.floor(n/3),a=Math.floor((n+1)/3),c=Math.floor((n+2)/3),b=n-c;
  for(const aa of new Set([a,c])){
    const bb=aa+w,base=W(n,aa,bb);
    for(let i=-1;i<=1;i++) for(let j=-1;j<=1;j++) if(aa+i<=bb+j){
      assert(W(n,aa+i,bb+j)<=base);++shapes;
    }
  }
  if(n<=128){assert.equal(symmetricByIntervals(n),W(n,a,b)+B(n,a-2)+B(n,c-2));++dpChecks;}
}
console.log('TOTAL literalCases='+literalCases+' exactPrimes='+literalPrimes+' weightedChainPairs='+chainPairs+
  ' balancedCases='+balancedCases+' balancedPrimes='+balancedPrimes+' shapeChecks='+shapes+
  ' independentIntervalDpChecks='+dpChecks+' violations=0');
