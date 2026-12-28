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

function bits(n){const r=[];for(let x=n;x;x&=x-1)r.push(31-Math.clz32(x&-x));return r;}
function components(m,adj){
  const out=[];
  while(m){
    let seen=m&-m,walk=seen;m^=seen;
    while(walk){
      const i=31-Math.clz32(walk&-walk);walk&=walk-1;
      const add=m&adj[i];m^=add;seen|=add;walk|=add;
    }
    out.push(seen);
  }
  return out;
}
let stars=0,largeStars=0,strict=0,maxStar=0,largestDimension=0;
function star(m,u,v,l,r){
  if(m===0)return 0n;
  const M=BigInt(m),c=C(u-1,l),d=C(v-1,r);
  const g=m===1?0n:m<r+2?1n:-BigInt(r+1)*C(m,r+2);
  return M*C(u,l+1)-c*(BigInt(u-1)*M+1n)-(l===0&&m>=2?M:0n)
    +M*C(v,r+1)-d*(BigInt(v)*M-C(m,2))+g;
}
for(let n=2;n<=96;n++)for(const g of opt(n)[1])for(let j=0;j+1<g.length;j++){
  const [a,b]=g[j],[c,d]=g[j+1];if(c!==b+2)continue;
  for(const [u,v,l,r] of [[b+1,n-b-1,b-a,d-c],[n-b-1,b+1,d-c,b-a]]){
    largestDimension=n;
    for(let m=2;m<=v+1;m++){
      const change=star(m,u,v,l,r)-star(m-1,u,v,l,r);
      assert(change<=0n);stars++;
      if(m>=3&&m<=r+2){assert(change<=-1n);strict++;}
      if(m>=4)largeStars++;
      maxStar=Math.max(maxStar,m);
    }
  }
}
console.log('exact star increments',JSON.stringify({largestDimension,stars,largeStars,strict,maxStar}));
const report={families:0,optimumFamilies:0,optimumChordal:0,optimumChordalAboveCap3:0,
  optimumNonChordal:0,connectedChordal:0,simplicialChecks:0,cliqueSeparators:0,
  exactSeparations:0,corrections:0,optimumCorrections:0,articulationCorrections:0,
  twoCliqueCorrections:0,nonemptyPeeledCore:0};
let obstruction=false;
for(let n=2;n<=5;n++){
  const F=faces(n),[max,optima]=opt(n);
  for(let t=1;t<n;t++){
    const rank=[];for(let x=0;x<1<<n;x++)if(pop(x)===t)rank.push(x);
    const bound=1<<rank.length;
    const pts=new Int32Array(bound);
    const adj=rank.map((x,i)=>rank.reduce((a,y,j)=>a|(pop(x^y)===2?1<<j:0),0));
    const isClique=new Uint8Array(bound);isClique[0]=1;
    const isChordal=new Uint8Array(bound);isChordal[0]=1;
    const ss=Array(bound);
    for(let m=1;m<bound;m++){
      const pivot=31-Math.clz32(m&-m);
      pts[m]=pts[m^(1<<pivot)]|(1<<rank[pivot]);
      isClique[m]=isClique[m^(1<<pivot)]&&((adj[pivot]&m)===(m^(1<<pivot)));
      ss[m]=bits(m).filter(j=>isClique[adj[j]&m]);
      isChordal[m]=ss[m].some(j=>isChordal[m^(1<<j)]);
    }
    for(let p=0;p<(2<<n);p++){
      if((p>>t&1)||!(p>>(t-1)&1)||!(p>>(t+1)&1))continue;
      const old=currentTruth(n,p),base=primes(old,F).length,optNow=BigInt(base)===max;
      const exact=new Int16Array(bound),primeCross=Array(bound);
      for(let m=0;m<bound;m++){
        const now=primes(old|pts[m],F);exact[m]=now.length-base;
        primeCross[m]=now.filter(f=>f.a<t&&t<f.b);
      }
      for(let m=1;m<bound;m++){
        report.families++;
        const cc=components(m,adj);
        if(!ss[m].length)report.nonemptyPeeledCore++;
        if(optNow){
          report.optimumFamilies++;
          if(isChordal[m]){
            report.optimumChordal++;assert(exact[m]<=cc.length*exact[1]);
            if(cc.length===1)report.connectedChordal++;
            const A=bits(m).map(j=>rank[j]);
            const d=new Map();
            for(const x of A)for(let i=0;i<n;i++){const y=x^(1<<i);d.set(y,(d.get(y)||0)+1);}
            if(Math.max(...d.values())>=4)report.optimumChordalAboveCap3++;
          }else report.optimumNonChordal++;
          for(const j of ss[m]){
            const a=m^(1<<j),s=adj[j]&m,b=s|(1<<j);
            const e=exact[m]-exact[a]-exact[b]+exact[s];
            assert(e===0||e===1);
            assert(exact[m]<=exact[a]);
            if(e){report.optimumCorrections++;assert(exact[b]-exact[s]<=-1);}
            report.simplicialChecks++;
          }
        }
        for(let s=m;s;s=(s-1)&m){
          if(!isClique[s])continue;
          const off=m^s,groups=components(off,adj);if(groups.length<2)continue;
          report.cliqueSeparators++;
          // Fix the first nonseparator component in piece 1 to remove symmetry.
          for(let g=1;g<(1<<groups.length)-1;g+=2){
            let a=s,b=s;for(let j=0;j<groups.length;j++){if(g>>j&1)a|=groups[j];else b|=groups[j];}
            const eps=primeCross[s].filter(f=>!primeCross[a].includes(f)&&!primeCross[b].includes(f)).length;
            assert(eps===0||eps===1);
            assert.equal(exact[m],exact[a]+exact[b]-exact[s]+eps);
            report.exactSeparations++;if(eps)report.corrections++;
            if(eps&&isClique[a]&&isClique[b])report.twoCliqueCorrections++;
            if(pop(s)===1)report.articulationCorrections+=eps;
          }
        }
        if(cc.length>1){
          assert.equal(exact[m],cc.reduce((z,c)=>z+exact[c],0));report.exactSeparations++;
        }
      }
      if(n===4&&t===2&&p===27){
        const word=ys=>ys.reduce((v,y)=>v|(1<<rank.indexOf(y)),0);
        const s=word([3,5]),a=s|word([9]),b=s|word([6]);
        assert.equal(exact[a|b]-exact[a]-exact[b]+exact[s],1);obstruction=true;
      }
    }
  }
}
assert(obstruction);assert(report.corrections>0);assert.equal(report.articulationCorrections,0);
console.log('literal bridge edits with complete separators n=2..5',JSON.stringify(report));

function wideFaces(n){
  const ret=[],powers=Array.from({length:n},(_,i)=>3**i);
  for(let k=0;k<3**n;k++){
    const parents=[];let L=0,U=0,q=k;
    for(let i=0;i<n;i++){
      const p=q%3;q=(q-p)/3;
      if(p===1)L|=1<<i;if(p!==0)U|=1<<i;if(p!==2)parents.push(k+(2-p)*powers[i]);
    }
    let M=0n,free=U^L;
    for(let z=free;;z=(z-1)&free){M|=1n<<BigInt(z|L);if(!z)break;}
    ret.push({L,U,a:pop(L),b:pop(U),M,parents});
  }
  return ret;
}
let fixtures=0,strictlyCompensated=0,witness;
for(let n=7;n<=9;n++){
  const F=wideFaces(n),[m,g]=opt(n);
  for(const b of g)for(let j=0;j+1<b.length;j++){
    const [l,l1]=b[j],[r0,r]=b[j+1],t=l1+1;
    if(r0!==t+1||l1===l||r===r0)continue;
    let old=0n;
    for(let x=0;x<1<<n;x++)if(b.some(([a,c])=>a<=pop(x)&&pop(x)<=c))old|=1n<<BigInt(x);
    assert.equal(BigInt(primes(old,F).length),m);
    const L=(1<<(t-1))-1;
    const a=1<<(t-1),c=1<<t,d=1<<(t+1);
    const S=[L|a,L|c],y=(L^1)|a|c,x=L|d;
    const add=xs=>xs.reduce((m,x)=>m|(1n<<BigInt(x)),old);
    const s=primes(add(S),F).length,u=primes(add([...S,y]),F).length,
      v=primes(add([...S,x]),F).length,w=primes(add([...S,x,y]),F).length;
    assert.equal(w-u-v+s,1);assert(v-s<=-1);assert(w<=u);
    fixtures++;if(v-s<-1)strictlyCompensated++;
    witness??={n,t,b,s,u,v,w};
  }
}
assert(fixtures>0);
console.log('literal optimum double-death and compensation',JSON.stringify({fixtures,strictlyCompensated,witness}));
