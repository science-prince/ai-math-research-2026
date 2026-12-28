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
let cases=0,points=0,profiles=0;const row=[];
for(let n=2;n<=15;n++){
  const [max,optima]=opt(n);profiles+=optima.length;
  for(const g of optima)for(let j=0;j+1<g.length;j++){
    const [a,b]=g[j],[bb,d0]=g[j+1];
    if(bb!==b+2)continue;
    const u=b+1,v=n-u,l=b-a,r=d0-bb;
    if(!l||!r)continue;
    const c=C(u-1,l),d=C(v-1,r);let top=null;
    for(const E of new Set([0,3*u,3*v,6*Math.min(u,v)])){
      if(E>6*Math.min(u,v))continue;
      const TL=Math.max(0,(2*E-6*u)/3),TR=Math.max(0,(2*E-6*v)/3);
      assert.equal(TL%2,0);assert.equal(TR%2,0);
      const x=6n*(C(u,l+1)-BigInt(u)*c+C(v,r+1)-BigInt(v)*d)
        +BigInt(E)*(c+d+1n)-BigInt(TL)*(c+2n)-BigInt(TR)*(d+2n)
        +3n*BigInt(Math.min(TL,TR))
        -3n*BigInt((r===1?TL:0)+(l===1?TR:0))/2n;
      if(top===null||x>top)top=x;points++;
    }
    assert(top<=0n);
    row.push(n+':'+u+':'+v+':'+l+':'+r+':'+max+':'+top);
    cases++;
  }
}
console.log('exact DP symmetric maximizing profiles n=2..15',profiles,'positive-width bridges',cases,'breakpoints',points);
console.log('rows n:u:v:left-width:right-width:optimum:scaled-upper-bound',row.join(' '));
assert.equal(cases,28);
function pop(x){let s=0;while(x){x&=x-1;s++;}return s;}
function faces(n){
  const ret=[];
  const powers=Array.from({length:n},(_,i)=>3**i);
  for(let k=0;k<3**n;k++){
    const parents=[];let L=0,U=0;let q=k;
    for(let i=0;i<n;i++){
      const x=q%3;q=(q-x)/3;
      if(x===1)L|=1<<i;
      if(x!==0)U|=1<<i;
      if(x!==2)parents.push(k+(2-x)*powers[i]);
    }
    let M=0,free=U^L;
    for(let z=free;;z=(z-1)&free){
      M|=1<<(z|L);if(!z)break;
    }
    ret.push({L,U,a:pop(L),b:pop(U),M,parents});
  }
  return ret;
}
function currentTruth(n,p){
  let mask=0;
  for(let x=0;x<1<<n;x++)if(p>>pop(x)&1)mask|=1<<x;
  return mask;
}
function primes(S,F){
  const trueFace=F.map(f=>(S&f.M)===f.M);
  return F.filter((f,j)=>trueFace[j]&&f.parents.every(g=>!trueFace[g]));
}
const counts={capEdits:0,optimal:0,oneSided:0,emptySides:0,bridges:0,
  positiveWidths:0,bothZero:0,crossRank4:0,maxRank4:0,
  properNonoptimalIncreases:0,cap3Not2:0,unrestrictedSingletonBoth:0};
for(let n=1;n<=5;n++){
  const F=faces(n),[max]=opt(n);
  for(let p=0;p<(2<<n);p++){
    const old=currentTruth(n,p),base=primes(old,F).length;
    assert.equal(BigInt(base),score(runs(p,n),n));
    for(let t=0;t<=n;t++){
      if(p>>t&1)continue;
      const rank=[];for(let x=0;x<1<<n;x++)if(pop(x)===t)rank.push(x);
      let a=t,b=t;while(a>0&&(p>>(a-1)&1))a--;while(b<n&&(p>>(b+1)&1))b++;
      const ell=t-1-a,r=b-t-1;
      for(let m=1;m<(1<<rank.length);m++){
        const A=[];let add=0;
        for(let j=0;j<rank.length;j++)if(m>>j&1){A.push(rank[j]);add|=1<<rank[j];}
        const D=new Map(),U=new Map(),E=[];
        for(const x of A)for(let i=0;i<n;i++){
          const y=x^(1<<i),G=(x>>i&1)?D:U;
          G.set(y,(G.get(y)||0)+1);
        }
        const cap=Math.max(...D.values(),...U.values()),both0=ell===0&&r===0;
        if(cap>3&&!both0)continue;
        const truth=old|add,now=primes(truth,F),delta=now.length-base;
        const full=primes(old|currentTruth(n,1<<t),F).length-base;
        if(cap>3){
          counts.unrestrictedSingletonBoth++;
          if(t===1||t===n-1)assert.equal(delta,A.length>=2?-1:0);
          else assert(delta*rank.length<=full*A.length);
          if(BigInt(base)===max)assert(delta<=0);
          continue;
        }
        counts.capEdits++;if(cap===3)counts.cap3Not2++;
        if(BigInt(base)===max){counts.optimal++;assert(delta<=0);}
        else if(delta>0)counts.properNonoptimalIncreases++;
        if(ell<0&&r<0){counts.emptySides++;assert.equal(delta,A.length);continue;}
        if(ell<0||r<0){
          counts.oneSided++;
          assert(delta*rank.length<=full*A.length);
          assert.equal(delta,ell<0?
            A.length*Number(C(n-t,r+1))-U.size*Number(C(n-t-1,r)):
            A.length*Number(C(t,ell+1))-D.size*Number(C(t-1,ell)));
          continue;
        }
        counts.bridges++;if(ell>0&&r>0)counts.positiveWidths++;if(both0)counts.bothZero++;
        for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)
          if(pop(A[i]^A[j])===2)E.push([A[i],A[j]]);
        const TL=[...D.values()].filter(x=>x===3).length,TR=[...U.values()].filter(x=>x===3).length;
        const B=ell&&r?E.filter(([x,y])=>D.get(x&y)===3&&U.get(x|y)===3).length:0;
        assert.equal(D.size,t*A.length-E.length+TL);
        assert.equal(U.size,(n-t)*A.length-E.length+TR);
        const crossing=now.filter(f=>f.a<t&&t<f.b&&(f.M&add)!==0);
        const V=crossing.filter(f=>f.b-f.a===4).length;
        if(V){counts.crossRank4++;counts.maxRank4=Math.max(counts.maxRank4,V);}
        assert.equal(crossing.length,E.length-2*((r?TL:0)+(ell?TR:0))+B-7*V);
        assert(crossing.length<=E.length);
        const Lp=now.filter(f=>f.b===t).length,Rp=now.filter(f=>f.a===t).length;
        const LR=A.length*Number(C(t,ell+1))-Lp,RR=A.length*Number(C(n-t,r+1))-Rp;
        assert(LR>=0&&RR>=0);
        if(!ell)assert.equal(LR,2*E.length-3*TL);
        if(!r)assert.equal(RR,2*E.length-3*TR);
        if(ell===1)assert(2*LR>=3*TR);
        if(r===1)assert(2*RR>=3*TL);
        if(ell>=2)assert.equal(LR,0);
        if(r>=2)assert.equal(RR,0);
        const d=Number(C(n-t-1,r)),c=Number(C(t-1,ell));
        assert.equal(delta,Lp+Rp+crossing.length-c*D.size-d*U.size);
        if(!ell&&r)assert.equal((delta+RR)*(r+1),d*((E.length-TR)*(r+1)-(n-t)*A.length*r));
        if(both0){
          if(t===1||t===n-1)assert.equal(delta,A.length>=2?-1:0);
          else assert(delta*rank.length<=full*A.length);
        }
      }
    }
  }
}
console.log('all literal ternary-cube replays n=1..5',JSON.stringify(counts));
