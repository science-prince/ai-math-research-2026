'use strict';
const assert=require('node:assert/strict');
function pop(x){let k=0;while(x){x&=x-1;k++;}return k;}
function B(n,k){if(k<0||k>n)return 0;let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return a;}
function bit(x){return 1n<<BigInt(x);}
let seed=0x6e1c0dad;
function rng(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
for(let n=1;n<=10;n++){
  const N=1<<n, axes=N-1;
  const ranks=Array.from({length:n+1},()=>[]);
  for(let x=0;x<N;x++)ranks[pop(x)].push(x);
  const rows=ranks.map(l=>l.reduce((m,x)=>m|bit(x),0n));
  const allRows=1<<(n+1);
  function runValue(u){
    let total=0;
    for(let a=0;a<=n;a++)if(u&(1<<a)){
      let b=a;while(b<n&&(u&(1<<(b+1))))b++;
      total+=B(n,a)*B(n-a,b-a);a=b;
    }
    return total;
  }
  const values=Array.from({length:allRows},(_,u)=>runValue(u)), best=Math.max(...values);
  const fmask=u=>rows.reduce((m,s,k)=>(u&(1<<k))?m|s:m,0n);
  const fs=Array.from({length:N},()=>Array(N)), faces=[];
  for(let fixed=0;fixed<N;fixed++)for(let x=fixed;;x=(x-1)&fixed){
    const free=axes^fixed;
    let mask=0n;
    for(let z=free;;z=(z-1)&free){mask|=bit(x|z);if(!z)break;}
    const a={fixed,x,mask,parents:[]};
    fs[fixed][x]=a;faces.push(a);
    if(!x)break;
  }
  for(const f of faces)for(let i=0;i<n;i++)if(f.fixed&(1<<i)){
    const base=axes^(1<<i);f.parents.push(fs[base&f.fixed][base&f.x].mask);
  }
  const count=M=>faces.reduce((v,f)=>(f.mask&M)===f.mask&&!f.parents.some(p=>(p&M)===p)?v+1:v,0);
  const neigh=x=>ranks[pop(x)].filter(y=>pop(y^x)===2);
  let exact=0,one=0,two=0,zero=0,skip=0,opt=0,fits=0,centered=0;
  function audit(u,t,L){
    const M=L.length, f=fmask(u);
    const low=t>0&&(u&(1<<(t-1)));
    const up=t<n&&(u&(1<<(t+1)));
    const mask=L.reduce((m,x)=>m|bit(x),0n);
    const before=values[u];
    assert.equal(pop(u&(1<<t)),0);
    let formula;
    if(low&&up){
      const inside=new Set(L), lower=new Map(), upper=new Map();
      let E=0;
      for(const x of L)for(let i=0;i<n;i++)if(x&(1<<i)){
        const hit=x^(1<<i);lower.set(hit,1+(lower.get(hit)||0));
      }else{
        const hit=x|(1<<i);upper.set(hit,1+(upper.get(hit)||0));
      }
      // Direct triangle check by intersecting independently generated Johnson neighbor lists.
      for(const x of L){
        const adj=neigh(x).filter(y=>y>x&&inside.has(y)); E+=adj.length;
        for(let i=0;i<adj.length;i++)for(let j=0;j<i;j++)if(pop(adj[i]^adj[j])===2){skip++;return;}
      }
      const E2=vs=>[...vs.values()].reduce((tot,d)=>tot+B(d,2),0);
      assert.equal(E2(lower),E);assert.equal(E2(upper),E);
      assert.equal(lower.size,t*M-E);assert.equal(upper.size,(n-t)*M-E);
      assert(2*E<=M*Math.min(t,n-t));
      let a=t-1,b=t+1;
      while(a>0&&(u&(1<<(a-1))))a--;
      while(b<n&&(u&(1<<(b+1))))b++;
      const ell=t-1-a,r=b-t-1,c=B(t-1,ell),d=B(n-t-1,r);
      formula=M*(B(t,ell+1)+B(n-t,r+1))-c*lower.size-d*upper.size+
        E*(1-2*(ell===0)-2*(r===0));
      two++;
    }else if(low||up){
      const shadow=new Set();
      let a=t,b=t;
      if(up){
        while(b<n&&(u&(1<<(b+1))))b++;
        for(const x of L)for(let i=0;i<n;i++)if(!(x&(1<<i)))shadow.add(x|(1<<i));
        formula=M*B(n-t,b-t)-shadow.size*B(n-t-1,b-t-1);
      }else{
        while(a>0&&(u&(1<<(a-1))))a--;
        for(const x of L)for(let i=0;i<n;i++)if(x&(1<<i))shadow.add(x^(1<<i));
        formula=M*B(t,t-a)-shadow.size*B(t-1,t-a-1);
      }
      const A=ranks[t].length, upper=M*(values[u|(1<<t)]-before);
      assert(formula*A<=upper);
      if(M>0&&M<A)assert(formula*A<upper,'expected strict interpolation');
      one++;
    }else {formula=M;zero++;}
    const actual=count(f|mask);
    assert.equal(actual,before+formula,'prime count formula');
    if(values[u]===best){assert(actual<=before,'optimum increased');opt++;}
    exact++;
    return formula;
  }
  if(n<=5){
    for(let u=0;u<allRows;u++){
      assert.equal(count(fmask(u)),values[u],'symmetric run formula');
      for(let t=0;t<=n;t++)if(!(u&(1<<t))){
        const rr=ranks[t];
        for(let m=0;m<(1<<rr.length);m++)audit(u,t,rr.filter((_,j)=>m&(1<<j)));
      }
    }
  }else{
    for(let u=0;u<allRows;u++)if(values[u]===best)for(let t=0;t<=n;t++)if(!(u&(1<<t))){
      assert.equal(count(fmask(u)),best);
      for(let i=0;i<8;i++){
        const rr=ranks[t];
        audit(u,t,rr.filter(x=>rng()%9<i&&((i%2===0)||pop(x^axes)%2===0)));
        // Pair-choice sets and a greedy sparse set give many nontrivial bridge inputs.
        let current=[], ld=new Map(), ud=new Map();
        const perm=[...rr];for(let j=perm.length-1;j>0;j--){
          const k=rng()%(j+1);[perm[k],perm[j]]=[perm[j],perm[k]];
        }
        for(const x of perm){
          const lower=[],upper=[];
          for(let j=0;j<n;j++)if(x&(1<<j))lower.push(x^(1<<j));else upper.push(x|(1<<j));
          if(!lower.some(a=>(ld.get(a)||0)>=2)&&!upper.some(a=>(ud.get(a)||0)>=2)){
            current.push(x);
            for(const a of lower)ld.set(a,1+(ld.get(a)||0));
            for(const a of upper)ud.set(a,1+(ud.get(a)||0));
          }
        }
        audit(u,t,current);
      }
    }
    for(let j=0;j<20;j++){
      const t=rng()%(n+1),u=(rng()%allRows)&~(1<<t);
      audit(u,t,ranks[t].filter(()=>rng()%16<1+(j%3)));
    }
  }
  if(n>=4&&n%2===0){
    const t=n/2,u=(3<<(t-2))|(3<<(t+1));
    const pairChoice=ranks[t].filter(x=>Array.from({length:t},(_,j)=>pop((x>>(2*j))&3)===1).every(Boolean));
    assert.equal(audit(u,t,pairChoice),t*2**(t-1));
    assert(values[u]<best);centered=1;
  }
  console.log(JSON.stringify({n,best,exact,one,two,zero,triangleRejected:skip,optimumCases:opt,centered}));
}
console.log('TRIANGLE_FREE_RANK_ADDITION_EXACT_REPLAY_PASS');
