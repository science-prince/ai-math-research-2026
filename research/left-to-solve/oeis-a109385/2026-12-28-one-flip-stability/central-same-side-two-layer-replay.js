'use strict';
const assert=require('node:assert/strict');
let seed=0x9f95ade3;
const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
const choose=(n,k)=>{
  if(k<0||k>n)return 0;
  let r=1;
  for(let i=1;i<=k;i++)r=r*(n-i+1)/i;
  return r;
};
function cube(n){
  const N=1<<n,A=N-1,sz=new Uint8Array(N),idx=new Uint32Array(N),R=Array.from({length:n+1},()=>[]);
  for(let x=0;x<N;x++){
    if(x){sz[x]=sz[x&(x-1)]+1;idx[x]=idx[x&(x-1)]+3**(31-Math.clz32(x&-x));}
    R[sz[x]].push(x);
  }
  const faces=[];
  for(let x=0;x<N;x++)for(let m=A^x;;m=(m-1)&(A^x)){
    const y=x|m,id=idx[x]+2*idx[m],verts=[],parents=[];
    for(let z=m;;z=(z-1)&m){verts.push(x|z);if(!z)break;}
    for(let z=x;z;z&=z-1)parents.push(id+idx[z&-z]);
    for(let z=A^y;z;z&=z-1)parents.push(id+2*idx[z&-z]);
    faces.push({x,y,id,verts,parents});if(!m)break;
  }
  const P=F=>{
    const good=new Uint8Array(3**n);
    for(const f of faces) good[f.id]=f.verts.every(v=>F[v]);
    return faces.filter(f=>good[f.id]&&!f.parents.some(p=>good[p]));
  };
  return {N,A,sz,R,P};
}
let allCases=0,allPrimes=0,allEqual=0,allD=0,allLong=0,allShort=0,allRaised=0;
for(let n=3;n<=9;n++){
  const {N,A,sz,R,P}=cube(n),w=Math.floor(n/3);
  let cases=0,tally=0,equality=0,dCases=0,L0=0,J0=0,K0=0;
  for(const a of new Set([Math.floor((n+1)/3),Math.floor((n+2)/3)])){
    const b=a+w,c=n-b,C=choose(n-a,w),W=choose(n,a)*C,LV=R[a-1].concat(R[a]);
    const exhaustive=n<=5;
    for(let m=0;m<(exhaustive?1<<LV.length:480);m++){
      const F=new Uint8Array(N);
      for(let k=a+1;k<=b;k++)for(const x of R[k])F[x]=1;
      LV.forEach((x,i)=>{F[x]=exhaustive?(m>>i)&1:
        m<4?(sz[x]===a-1?m&1:(m>>1)&1):
        ((rng()>>>24) < (sz[x]===a-1?[0,31,95,159,223,256][m%6]:
           [0,37,107,178,227,256][Math.floor(m/6)%6])?1:0);});
      const T=R[a-1].filter(x=>F[x]), D=R[a].filter(x=>!F[x]), allow=new Uint32Array(N);
      let L=0,J=0,K=0,X=0;
      for(const z of T){
        for(let s=A^z;s;s&=s-1)if(F[z|(s&-s)])allow[z]|=s&-s;
        const d=sz[allow[z]];
        if(d<=w) J++;
        else L+=choose(d,w+1);
      }
      for(const y of R[a+1]){
        let nr=0;for(let s=y;s;s&=s-1) nr+=F[y^(s&-s)];
        if(!nr)K+=choose(n-a-1,w-1);
      }
      for(const u of R[a])if(F[u])for(const v of R[b])if((u&v)===u)
        for(let s=u;s;s&=s-1){
          const z=u^(s&-s),d=v^z;
          if(F[z]&&(allow[z]&d)===d){++X;break;}
        }
      const got=[0,0,0,0], PS=P(F);
      for(const {x,y} of PS){
        if(sz[x]===a-1&&sz[y]===b) got[1]++;
        else if(sz[x]===a-1) got[2]++;
        else if(sz[x]===a+1&&sz[y]===b) got[3]++;
        else {assert.equal(sz[x],a);assert.equal(sz[y],b);got[0]++;}
      }
      assert.deepEqual(got,[W-C*D.length-X,L,J,K]);
      assert((w+1)*L<=a*X);
      assert((a+1)*K<=w*C*D.length);
      assert((c+1)*J<=a*D.length);
      assert(PS.length<=W);
      const expected=!D.length&&(!T.length||(a===w+1&&T.length===R[a-1].length));
      assert.equal(PS.length===W,expected);
      cases++;tally+=PS.length;equality+=Number(expected);dCases+=Number(!!D.length);L0+=L;J0+=J;K0+=K;
    }
  }
  allCases+=cases;allPrimes+=tally;allEqual+=equality;allD+=dCases;allLong+=L0;allShort+=J0;allRaised+=K0;
  console.log('n='+n+' cases='+cases+' primeIdentities='+tally+' equality='+equality+
    ' nonemptyDeletion='+dCases+' long='+L0+' short='+J0+' raised='+K0);
}
console.log('TOTAL cases='+allCases+' exactPrimeIdentities='+allPrimes+' exactEquality='+allEqual+
 ' strictlyInferiorWithDeletion='+allD+' long='+allLong+' short='+allShort+' raised='+allRaised+' violations=0');
