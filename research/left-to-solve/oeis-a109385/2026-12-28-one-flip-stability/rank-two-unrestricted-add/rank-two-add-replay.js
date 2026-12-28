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
function graphReplay(n,rank,mask,l,r){
  const adj=new Int32Array(n),edges=[];
  for(let j=0;j<rank.length;j++)if(mask>>BigInt(j)&1n){
    const x=rank[j],i=31-Math.clz32(x&-x),k=31-Math.clz32(x^(1<<i));
    adj[i]|=1<<k;adj[k]|=1<<i;edges.push([i,k]);
  }
  const deg=Array.from(adj,pop),M=BigInt(edges.length),v=n-2,K=r+2,d=C(v-1,r);
  let N1=0,N2=0,T=0,M0=0,UR=0n;
  for(const [x,y] of edges){
    const com=pop(adj[x]&adj[y]);if(!com)M0++;
    UR+=C(deg[x]-1,r+1)+C(deg[y]-1,r+1)-C(com,r+1);
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
    const d3=(adj[i]>>j&1)+(adj[i]>>k&1)+(adj[j]>>k&1);
    if(d3===1)N1++;else if(d3===2)N2++;else if(d3===3)T++;
  }
  assert.equal(BigInt(N1+2*N2+3*T),BigInt(v)*M);
  assert.equal(BigInt(N2+3*T),deg.reduce((s,x)=>s+C(x,2),0n));
  const clique=new Uint8Array(1<<n);clique[0]=1;
  for(let m=1;m<1<<n;m++){
    const p=m&-m,i=31-Math.clz32(p),off=m^p;
    clique[m]=clique[off]&&(adj[i]&off)===off;
  }
  let P1=0,P2=0,high=0;
  for(let i=0;i<n;i++)if(deg[i]>=2){
    const k=Math.min(K,deg[i]),m=adj[i];
    for(let q=m;q;q=(q-1)&m)if(pop(q)===k&&(l===0||!clique[q]))P1++;
    if(deg[i]>=K)high++;
  }
  if(l===1)for(let m=1;m<1<<n;m++)if(clique[m]){
    const s=pop(m);if(s<3||s>r+3)continue;
    if(s===r+3){P2++;continue;}
    let ext=(1<<n)-1;
    for(let q=m;q;q&=q-1)ext&=adj[31-Math.clz32(q&-q)];
    if(!ext)P2++;
  }
  const LR=l===0?-deg.filter(x=>x>=2).length:M0-deg.filter(x=>x>0).length;
  const R=M*C(v,r+1)-BigInt(N1+N2+T)*d;
  const delta=BigInt(LR+P1+P2)+R-UR;
  return {delta,P1,P2,high,N1,N2,T,M0};
}
function rankMask(g){
  let p=0;for(const [a,b] of g)for(let j=a;j<=b;j++)p|=1<<j;
  return p;
}
let seed=1972264135;
function randomBits(bitCount,density){
  let m=0n;
  for(let j=0;j<bitCount;j++){
    seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;
    if((seed>>>0)%100<density)m|=1n<<BigInt(j);
  }
  return m;
}
let exact={profiles:0,certifiedFalseRanks:0,dimension9Profiles:0,dimension9FalseRanks:0,
  testedCases:0,patterns:0,nonemptyProperTies:0,independentLiteralChecks:0,
  independentGraphChecks:0,polyTerms:0,dimension7LargeCases:0};
for(let n=2;n<=9;n++){
  const [max,G]=opt(n);exact.dimension9Profiles+=G.length;
  for(const g of G){
    const p=rankMask(g);
    if(n<=7)exact.profiles++;
    for(let t=0;t<=n;t++)if(!(p>>t&1)){
      assert(t<=2||n-t<=2);exact.dimension9FalseRanks++;
      if(n>7)continue;
      exact.certifiedFalseRanks++;
      const fixture=makeFaceFixture(n,p,t),{rank}=fixture;
      const {tab,terms}=fixture.allScores();assert.equal(BigInt(tab[0]),max);
      if(n===7&&tab.length===1<<21)exact.dimension7LargeCases++;
      exact.testedCases++;exact.polyTerms+=terms;
      for(let i=0;i<tab.length;i++){
        assert(BigInt(tab[i])<=max);
        if(i>0&&i+1<tab.length&&BigInt(tab[i])===max)exact.nonemptyProperTies++;
      }
      exact.patterns+=tab.length;
      const l0=g.find(([a,b])=>b===t-1),r0=g.find(([a,b])=>a===t+1);
      let picks=new Set([0,tab.length-1]);
      for(let k=1;k<=128;k++)picks.add(Number(randomBits(rank.length,k%100)));
      for(const i of picks){
        assert.equal(fixture.literal(BigInt(i)),tab[i]);exact.independentLiteralChecks++;
        if(t===2&&l0&&r0){
          const d=graphReplay(n,rank,BigInt(i),l0[1]-l0[0],r0[1]-r0[0]);
          assert.equal(d.delta,BigInt(tab[i])-max);
          exact.independentGraphChecks++;
        }
      }
    }
  }
}
console.log('exact all-pattern subset transform and dimension-nine roster',JSON.stringify(exact));
let small={profiles:0,edits:0,offOptimumGains:0,cliqueyEdits:0};
for(let n=3;n<=5;n++){
  const [max]=opt(n);
  for(let p=0;p<2<<n;p++)if(!(p>>2&1)&&(p>>1&1)&&(p>>3&1)){
    const fs=makeFaceFixture(n,p,2),{rank}=fs,base=fs.literal(0n);
    let ell=p&1,r=0;while(3+r<n&&(p>>(4+r)&1))r++;
    small.profiles++;
    const {tab}=fs.allScores();
    for(let i=0;i<tab.length;i++){
      const d=graphReplay(n,rank,BigInt(i),ell,r);
      assert.equal(d.delta,BigInt(tab[i]-base));
      assert.equal(tab[i],fs.literal(BigInt(i)));
      if(d.delta>0){assert(BigInt(base)<max);small.offOptimumGains++;}
      small.edits++;if(d.P2)small.cliqueyEdits++;
    }
  }
}
console.log('all graph-score and literal comparisons in small bridges',JSON.stringify(small));
let large={profiles:0,counts:0,positiveForbidden:0,narrowMargins:0,high:0,triangles:0,maxEdges:0};
for(let n=7;n<=18;n++){
  const [max,G]=opt(n);
  for(const g of G){
    // Reflect first when the relevant missing rank is n-2; deduplicate below.
    for(const gg of [g,g.map(([a,b])=>[n-b,n-a]).reverse()]){
      const p=rankMask(gg);
      if(p>>2&1)continue;
      const l=gg.find(([a,b])=>b===1),r=gg.find(([a,b])=>a===3);
      if(!l||!r)continue;
      const rank=[];for(let x=0;x<1<<n;x++)if(pop(x)===2)rank.push(x);
      const almostFull=(1n<<BigInt(rank.length))-1n,todo=new Set([0n,almostFull]);
      // Avoid literal dense neighbor-clique explosion above small dimensions.
      for(let k=0;k<30;k++)todo.add(randomBits(rank.length,(k%10)*9+5));
      // Deterministic examples: complete bipartite, clustered triangles and cliques.
      for(let type=0;type<3;type++){
        let m=0n;
        for(let i=0;i<rank.length;i++){
          const f=rank[i],a=31-Math.clz32(f&-f),b=31-Math.clz32(f^(1<<a));
          const keep=type===0?((a%2)!==(b%2)):type===1?(Math.floor(a/3)===Math.floor(b/3)):true;
          if(keep)m|=1n<<BigInt(i);
        }
        todo.add(m);
      }
      const fs=n<=9?makeFaceFixture(n,p,2):null;
      large.profiles++;
      for(const m of todo){
        const d=graphReplay(n,rank,m,l[1]-l[0],r[1]-r[0]);
        assert(d.delta<=0n);if(fs)assert.equal(d.delta,BigInt(fs.literal(m))-max);
        large.counts++;if(d.high)large.high++;if(d.T)large.triangles++;
        if(r[1]-r[0]===2)large.narrowMargins++;
        large.maxEdges=Math.max(large.maxEdges,m.toString(2).replaceAll('0','').length);
      }
    }
  }
}
console.log('optimal rank-two graph replay including dense cases',JSON.stringify(large));
