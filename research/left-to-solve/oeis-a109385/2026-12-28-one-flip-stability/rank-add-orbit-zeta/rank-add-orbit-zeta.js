'use strict';
// Enumerate all partial fills of one missing rank depending on at most four distinguished coordinates.
// Exact Möbius/Zeta evaluation: every candidate face is determined by its special face and ordinary rank interval.
const assert=require('node:assert/strict');
const args=process.argv.slice(2).map(Number);
const NMAX=args[0]||22, KMAX=args[1]||4;
function C(n,k){if(k<0||k>n)return 0n;let x=1n;for(let j=1;j<=k;j++)x=x*BigInt(n-j+1)/BigInt(j);return x;}
function pop(x){let r=0;while(x){x&=x-1;r++;}return r;}
function optimum(n){
  const weight=Array.from({length:n+1},(_,a)=>Array.from({length:n+1},(_,b)=>C(n,a)*C(n-a,b-a)));
  const best=[], ways=[];
  for(let b=0;b<=n;b++){
    best[b]=b===0?0n:best[b-1];ways[b]=b===0?[-1]:[-1];
    for(let a=0;a<=b;a++){
      const x=weight[a][b]+(a<2?0n:best[a-2]);
      if(x>best[b]){best[b]=x;ways[b]=[a];}
      else if(x===best[b]) ways[b].push(a);
    }
  }
  function enumerate(b){if(b<0)return [[]];return ways[b].flatMap(a=>a<0?enumerate(b-1):enumerate(a-2).map(prev=>[...prev,[a,b]]));}
  const profiles=enumerate(n);
  return {weight,best:best[n],profiles};
}
function special(k){
  const scale=1<<k,a=Array.from({length:3**k},(_,id)=>{
    let x=id, fixed=0,on=0;const up=[];
    for(let i=0;i<k;i++){
      const b=x%3;x=(x-b)/3;
      if(b){fixed|=1<<i;if(b===2)on|=1<<i;up.push(id-b*3**i);}
    }
    const vs=[];for(let j=0;j<scale;j++)if((j&fixed)===on)vs.push(j);
    return {id,fixed,on,up,vs};
  });
  return a;
}
const exc=Array.from({length:KMAX+1},(_,k)=>special(k));
function compile(n,k,runs,t) {
  const m=n-k,N=m+1;
  const rbase=new Array(n+1).fill(false);
  for(const [a,b] of runs)for(let i=a;i<=b;i++)rbase[i]=true;
  assert(!rbase[t]);
  const bad=[0];for(let j=0;j<=n;j++)bad.push(bad[j]+Number(!rbase[j]&&j!==t));
  const w=new Array(1<<k).fill(-1);
  const selected=[];for(let x=0;x<(1<<k);x++)if(0<=t-pop(x)&&t-pop(x)<=m){w[x]=selected.length;selected.push(x);}
  const sz=1<<selected.length;
  const mats=exc[k].map(p=>{
    const a=new Int32Array(N*N).fill(-1);
    for(let lo=0;lo<=m;lo++)for(let hi=lo;hi<=m;hi++){
      let R=0;
      for(const v of p.vs){
        const off=pop(v);
        if(bad[off+hi+1]!==bad[off+lo]){R=-1;break;}
        if(off+lo<=t&&t<=off+hi)R|=1<<w[v];
      }
      a[lo*N+hi]=R;
    }
    return a;
  });
  const B=Array(sz).fill(0n), cats=[];
  const shape=Array.from({length:N},(_,lo)=>Array.from({length:N},(_,hi)=>C(m,lo)*C(m-lo,hi-lo)));
  let candidateCount=0,terms=0;
  for(const p of exc[k])for(let lo=0;lo<=m;lo++)for(let hi=lo;hi<=m;hi++){
    const j=lo*N+hi,R=mats[p.id][j];
    if(R<0)continue;
    const D=[];
    function keep(T){if(T>=0){assert.equal(T&R,R);D.push(T^R);}}
    for(const parent of p.up)keep(mats[parent][j]);
    if(lo>0)keep(mats[p.id][j-N]);
    if(hi<m)keep(mats[p.id][j+1]);
    if(D.includes(0))continue;
    const minimal=[...new Set(D)].filter(a=>!D.some(b=>a!==b&&(a&b)===b));
    const W=shape[lo][hi];
    assert(W>0n);
    candidateCount++;
    cats.push([R,minimal,W]);
    function add(i,j,s){if(i===minimal.length){B[j]+=s;terms++;return;}add(i+1,j,s);add(i+1,j|minimal[i],-s);}
    add(0,R,W);
  }
  // Zeta transform (subset sums over all possible allowed special assignments).
  for(let i=1;i<sz;i<<=1)for(let j=0;j<sz;j+=i<<1)for(let a=j;a<j+i;a++)B[a+i]+=B[a];
  return {B,selected,candidateCount,terms,cats};
}
function actualDirect(n,k,runs,t,X,sel){
  const m=n-k,N=1<<n, whole=N-1;
  const base=Array(n+1).fill(false);
  for(const [a,b] of runs)for(let i=a;i<=b;i++)base[i]=true;
  const truth=x=>{
    const r=pop(x);if(r!==t)return base[r];
    const special=x>>m,d=sel.indexOf(special);return d>=0&&((X>>d)&1)!==0;
  };
  const tmp=Array.from({length:N},()=>new Int8Array(N).fill(-1));
  for(let s=0;s<N;s++)for(let x=s;;x=(x-1)&s){
    const free=whole^s;
    let V=1;
    for(let z=free;;z=(z-1)&free){if(!truth(x|z)){V=0;break;}if(z===0)break;}
    tmp[s][x]=V;if(x===0)break;
  }
  let out=0n;
  for(let s=0;s<N;s++)for(let x=s;;x=(x-1)&s){
    if(tmp[s][x]){
      let prime=true;
      for(let d=0;d<n;d++)if((s&(1<<d))&&tmp[s^(1<<d)][x&~(1<<d)]){prime=false;break;}
      if(prime)out++;
    }
    if(x===0)break;
  }
  return out;
}
function shadowDegreeModel(n,k,t,sel){
  const m=n-k, index=new Map(sel.map((v,i)=>[v,i])), rows=[];
  const bitOf=x=>index.has(x)?1<<index.get(x):0;
  for(let s=0;s<(1<<k);s++){
    const w=pop(s), h=t-1-w, l=t+1-w;
    if(0<=h&&h<=m){
      let B=0;for(let j=0;j<k;j++)if(!(s&(1<<j)))B|=bitOf(s|(1<<j));
      rows.push([bitOf(s),m-h,B]);
    }
    if(0<=l&&l<=m){
      let B=0;for(let j=0;j<k;j++)if(s&(1<<j))B|=bitOf(s^(1<<j));
      rows.push([bitOf(s),l,B]);
    }
  }
  return x=>{
    let degree=0;for(const [a,w,b] of rows)degree=Math.max(degree,((x&a)!==0?w:0)+pop(x&b));return degree;
  };
}
let all=0,strictBeyond=0,legalGroups=0,mods=0,audits=0;
for(let n=2;n<=NMAX;n++){
  const {best,profiles}=optimum(n);
  let done=0, beyond=0, tied=0,maxPartial=0n, orbits=0, matches=0;
  for(const runs of profiles){
    const active=runs.reduce((s,[a,b])=>{
      for(let k=a;k<=b;k++)s.add(k);return s;
    },new Set());
    for(let t=0;t<=n;t++)if(!active.has(t)){
      const k=Math.min(KMAX,n), R=compile(n,k,runs,t), E=R.B.length-1;
      assert.equal(R.B[0],best,'base score');
      orbits++;legalGroups++;
      const left=runs.find(([,b])=>b===t-1),right=runs.find(([a])=>a===t+1);
      const widths=left&&right?[left[1]-left[0],right[1]-right[0]]:null;
      const degree=widths?shadowDegreeModel(n,k,t,R.selected):null;
      for(let x=0;x<=E;x++){
        if(R.B[x]>best){console.log('COUNTEREXAMPLE',JSON.stringify({n,k,t,runs,x,selected:R.selected,score:R.B[x].toString(),best:best.toString()}));process.exit(2);}
        if(x>0&&x<E){
          if(R.B[x]===best)tied++;
          if(degree){const K=degree(x),a=Math.min(...widths),b=Math.max(...widths);
            const safe=K<=2||(a>=K-1&&(b>=K+1||(K>=10&&b>=K)))||(K>=8&&a>=K);
            if(!safe){beyond++;strictBeyond++;}}

          if(R.B[x]>maxPartial)maxPartial=R.B[x];
        }
      }
      if(n<=8){
        const xs=new Set([0,E,Math.floor(E/3),Math.floor(E/2),E-1].filter(x=>x>=0));
        for(const x of xs){assert.equal(R.B[x],actualDirect(n,k,runs,t,x,R.selected),'direct cube replay');audits++;}
      }
      done+=R.B.length;mods+=R.candidateCount;matches+=R.terms;
    }
  }
  all+=done;
  console.log(JSON.stringify({n,k:Math.min(KMAX,n),best:best.toString(),symmetricProfiles:profiles.length,orbits,patterns:done,tiedNontrivial:tied,outsideConvenientCap:beyond,maxPartial:maxPartial.toString(),cumulativeExactCases:all,directSmallAudits:audits,MobiusTerms:matches}));
}
console.log(JSON.stringify({NMAX,KMAX,groups:legalGroups,patterns:all,directIndependentAudits:audits,refinedCandidates:mods,strictBeyond}));
console.log('RANK_ADDITION_ORBIT_ZETA_EXACT_PASS');
