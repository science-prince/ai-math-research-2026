'use strict';
// Enumerate all partial fills of one missing rank depending on at most four distinguished coordinates.
// Exact Möbius/Zeta evaluation: every candidate face is determined by its special face and ordinary rank interval.
const assert=require('node:assert/strict');
const args=process.argv.slice(2).map(Number);
const NMAX=args[0]||16, KMAX=5;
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
  const mats=exc[k].map(p=>{
    const a=new Float64Array(N*N).fill(-1);
    for(let lo=0;lo<=m;lo++)for(let hi=lo;hi<=m;hi++){
      let R=0;
      for(const v of p.vs){
        const off=pop(v);
        if(bad[off+hi+1]!==bad[off+lo]){R=-1;break;}
        if(off+lo<=t&&t<=off+hi)R=(R|(1<<w[v]))>>>0;
      }
      a[lo*N+hi]=R;
    }
    return a;
  });
  const B=new Map();
  const shape=Array.from({length:N},(_,lo)=>Array.from({length:N},(_,hi)=>C(m,lo)*C(m-lo,hi-lo)));
  let candidateCount=0,terms=0;
  for(const p of exc[k])for(let lo=0;lo<=m;lo++)for(let hi=lo;hi<=m;hi++){
    const j=lo*N+hi,R=mats[p.id][j];
    if(R<0)continue;
    const D=[];
    function keep(T){if(T>=0){assert.equal((T&R)>>>0,R);D.push((T^R)>>>0);}}
    for(const parent of p.up)keep(mats[parent][j]);
    if(lo>0)keep(mats[p.id][j-N]);
    if(hi<m)keep(mats[p.id][j+1]);
    if(D.includes(0))continue;
    const minimal=[...new Set(D)].filter(a=>!D.some(b=>a!==b&&((a&b)>>>0)===b));
    const W=shape[lo][hi];
    assert(W>0n);
    candidateCount++;
    function add(i,j,s){if(i===minimal.length){B.set(j,(B.get(j)||0n)+s);terms++;return;}add(i+1,j,s);add(i+1,(j|minimal[i])>>>0,-s);}
    add(0,R,W);
  }
  return {B,selected,candidateCount,terms};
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

function permutations(K){
  const out=[];
  function r(l,m){if(l.length===K){out.push(l);return;}for(let i=0;i<K;i++)if(!(m&(1<<i)))r([...l,i],m|(1<<i));}
  r([],0);return out;
}
function project(full,part){
  let out=0;for(let j=0;j<part.length;j++)if(full&(1<<part[j]))out|=1<<j;return out;
}
function assemble(center,outer,cm,xm){
  let full=0;for(let j=0;j<center.length;j++)if(cm&(1<<j))full|=1<<center[j];
  for(let j=0;j<outer.length;j++)if(xm&(1<<j))full|=1<<outer[j];
  return full;
}
function middleOrbits(k,R){
  const {selected}=R, center=[],outer=[];
  for(let i=0;i<selected.length;i++){const j=pop(selected[i]);(j===2||j===3?center:outer).push(i);}
  const pos=new Map(center.map((i,j)=>[selected[i],j]));
  const perms=permutations(k).map(p=>Int32Array.from(center,i=>{
    let v=0;for(let j=0;j<k;j++)if(selected[i]&(1<<j))v|=1<<p[j];
    const t=pos.get(v);assert.notEqual(t,undefined);return 1<<t;
  }));
  const seen=new Uint8Array(1<<center.length), reps=[];
  for(let m=0;m<seen.length;m++)if(!seen[m]){
    reps.push(m);
    // Every group element acts on this center choice. Main evaluation scans each outer assignment.
    const bits=[];for(let j=0;j<center.length;j++)if(m&(1<<j))bits.push(j);
    for(const p of perms){let z=0;for(const j of bits)z|=p[j];seen[z]=1;}
  }
  return {center,outer,reps};
}
function directOrbit(n,k,runs,t,X,sel){
  const m=n-k,ord=m+1;
  const M=exc[k].map(q=>{
    const table=new Uint8Array(ord*ord);
    for(let a=0;a<=m;a++)for(let b=a;b<=m;b++){
      let good=true;
      for(const e of q.vs)for(let h=a;h<=b;h++){
        const r=h+pop(e);
        if(r===t){
          const i=sel.indexOf(e);
          assert(i>=0);
          if(((X>>>i)&1)===0)good=false;
        }else if(!runs.some(([lo,hi])=>lo<=r&&r<=hi))good=false;
      }
      table[a*ord+b]=Number(good);
    }
    return table;
  });
  let val=0n;
  for(const q of exc[k])for(let a=0;a<=m;a++)for(let b=a;b<=m;b++){
    const i=a*ord+b;
    if(M[q.id][i] && !(a>0&&M[q.id][i-ord]) && !(b<m&&M[q.id][i+1]) &&
        q.up.every(j=>!M[j][i]))val+=C(m,a)*C(m-a,b-a);
  }
  return val;
}
function solve(n,k,runs,t,best){
  const H=compile(n,k,runs,t), {center,outer,reps}=middleOrbits(k,H);
  const raw=[...H.B].filter(([,v])=>v!==0n);
  // Independently prove coefficient invariance for adjacent transpositions; they generate S_k.
  const loc=new Map(H.selected.map((v,i)=>[v,i]));
  for(let j=0;j+1<k;j++){
    const perm=H.selected.map(v=>{
      const toggle=((v>>j)^(v>>(j+1)))&1,v2=v^(toggle<<j)^(toggle<<(j+1));
      const i=loc.get(v2);assert.notEqual(i,undefined);
      return 1<<i;
    });
    for(const [m,c] of raw){
      let rot=0;
      for(let z=m;z;z=(z&(z-1))>>>0)rot|=perm[31-Math.clz32(z&-z)];
      assert.equal(H.B.get(rot>>>0)||0n,c,'transposition coefficient invariance');
    }
  }
  const budget=raw.reduce((s,[,v])=>s+(v<0n?-v:v),0n);
  assert(budget<2n**53n,'nonexact float threshold');
  const numBest=Number(best);assert(BigInt(numBest)===best);
  const M=Int32Array.from(raw,([m])=>project(m,center)), O=Int32Array.from(raw,([m])=>project(m,outer));
  const W=Float64Array.from(raw,([,v])=>Number(v));
  const smallN=1<<outer.length,T=new Float64Array(smallN);
  let checks=0,ma=-1, maPartial=-1, tied=0, unsignedChecks=0;
  if(H.selected.length===32){
    for(const x of [0x80000000,0xffffffff,0x7fffffff,0xaaaa5555]){
      const w=raw.reduce((v,[y,c])=>((x&y)>>>0)===y?v+c:v,0n);
      assert.equal(w,directOrbit(n,k,runs,t,x,H.selected),'unsigned 32-bit independent check');
      unsignedChecks++;
    }
  }
  for(const m of reps){
    T.fill(0);
    for(let j=0;j<W.length;j++)if((M[j]&m)===M[j])T[O[j]]+=W[j];
    for(let k=1;k<smallN;k<<=1)for(let r=0;r<smallN;r+=2*k)for(let j=r;j<r+k;j++)T[j+k]+=T[j];
    for(let z=0;z<smallN;z++){
      const v=T[z];if(v>numBest){
        console.log(JSON.stringify({COUNTEREXAMPLE:true,n,t,runs,center:m,outer:z,value:v,best:numBest,
          fullMask:assemble(center,outer,m,z)>>>0,selected:H.selected}));
        process.exit(2);
      }
      if(v>ma)ma=v;
      const full=!m&&!z||m===(1<<center.length)-1&&z===smallN-1;
      if(!full&&v>maPartial)maPartial=v;
      if(!full&&v===numBest)tied++;
      if(n<=8&&z===0&&checks<6){
        const x=assemble(center,outer,m,z);
        assert.equal(BigInt(v),actualDirect(n,k,runs,t,x,H.selected));
        checks++;
      }
    }
  }
  assert.equal(ma,numBest);
  return {evaluated:reps.length*smallN,covered:2**H.selected.length,maPartial,tied,checks,unsignedChecks,center:reps.length,polynomialTerms:raw.length};
}
let evaluated=0,covered=0,checks=0,catalog=0,unsignedChecks=0;
for(let n=2;n<=NMAX;n++){
  const k=Math.min(KMAX,n),{best,profiles}=optimum(n);
  let local=0,nEval=0,nRaw=0,ties=0,maxPartial=-1;
  for(const runs of profiles){
    const active=new Set();for(const [a,b] of runs)for(let j=a;j<=b;j++)active.add(j);
    for(let t=0;t<=n;t++)if(!active.has(t)){
      const v=solve(n,k,runs,t,best);
      local++;nEval+=v.evaluated;nRaw+=v.covered;ties+=v.tied;
      checks+=v.checks;unsignedChecks+=v.unsignedChecks;maxPartial=Math.max(maxPartial,v.maPartial);
    }
  }
  evaluated+=nEval;covered+=nRaw;catalog+=local;
  console.log(JSON.stringify({n,k,profiles:profiles.length,groups:local,evaluatedRepresentatives:nEval,fullPatternsCovered:nRaw,maxPartial,best:best.toString(),ties}));
}
console.log(JSON.stringify({maxN:NMAX,groups:catalog,evaluated,covered,directIndependentChecks:checks,unsignedChecks}));
console.log('FIVE_EXCEPTIONAL_COORDINATE_MITM_EXACT_PASS');
