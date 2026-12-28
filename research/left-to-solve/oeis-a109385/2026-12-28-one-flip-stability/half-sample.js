'use strict';
const crypto=require('node:crypto');
const {performance}=require('node:perf_hooks');
function bin(n,k){let a=1;for(let i=1;i<=k;i++) a=a*(n-i+1)/i;return Math.round(a);}
function optima(n){
  const best=[0],words=[[0]];
  for(let hi=0;hi<=n;hi++){
    let score=best[hi],ws=words[hi].slice();
    for(let lo=0;lo<=hi;lo++){
      const old=Math.max(0,lo-1);
      const c=best[old]+bin(n,lo)*bin(n-lo,hi-lo);
      if(c<score)continue;
      if(c>score){score=c;ws=[];}
      for(const w of words[old])ws.push(w|(((1<<(hi-lo+1))-1)<<lo));
    }
    best.push(score);words.push(ws);
  }
  return [best[n+1],words[n+1]];
}
function oracle(n,profile,initial){
  const nv=2**n, nf=3**n, pow3=Array.from({length:n},(_,i)=>3**i);
  const pc=new Uint8Array(nv), lo=new Uint8Array(nf), hi=new Uint8Array(nf);
  const on=new Uint8Array(nf), holes=new Uint8Array(nf), acts=new Uint8Array(nf);
  const wasPrime=new Uint8Array(nf), lookup=new Map(), gained=new Set();
  const groups=[];
  for(let a=0;a<=n;a++)if((profile>>>a)&1){
    let b=a;while(b<n&&((profile>>>(b+1))&1))b++;
    for(let k=a;k<=b;k++)groups[k]=[a,b];
    a=b;
  }
  for(let x=1;x<nv;x++)pc[x]=pc[x>>1]+(x&1);
  const trueAt=x=>Boolean((profile>>>pc[x])&1);
  function children(k,fn){
    for(let i=0,j=k;i<n;i++,j=(j/3)|0)if(j%3===0){fn(k+pow3[i]);fn(k+2*pow3[i]);}
  }
  for(let k=0;k<nf;k++){
    let a=0,b=0,v=k;
    for(let i=0;i<n;i++,v=(v/3)|0){
      const d=v%3;if(d===2)a++;if(d!==1)b++;
    }
    lo[k]=a;hi[k]=b;
    if(groups[a] && b<=groups[a][1]){on[k]=1;children(k,c=>acts[c]++);}
  }
  let score=0;
  for(let k=0;k<nf;k++)if(on[k]&&!acts[k]){wasPrime[k]=1;score++;}
  if(score!==initial)throw Error(JSON.stringify({n,profile,initial,score}));
  function incident(x){
    if(lookup.has(x))return lookup.get(x);
    const ids=new Int32Array(nv);
    for(let i=0;i<n;i++){
      const a=pow3[i]*(((x>>>i)&1)+1);
      for(let j=0;j<1<<i;j++)ids[j+(1<<i)]=ids[j]+a;
    }
    const out=ids.filter(k=>on[k]);
    lookup.set(x,out);return out;
  }
  function removePrime(k){score--;gained.delete(k);}
  function addPrime(k){score++;if(!wasPrime[k])gained.add(k);}
  function remove(x){
    for(const k of incident(x))if(holes[k]++===0){
      if(!acts[k])removePrime(k);
      children(k,j=>{if(--acts[j]===0&&on[j]&&!holes[j])addPrime(j);});
    }
  }
  function restore(x){
    for(const k of incident(x))if(--holes[k]===0){
      if(!acts[k])addPrime(k);
      children(k,j=>{if(acts[j]++===0&&on[j]&&!holes[j])removePrime(j);});
    }
  }
  function run(xs,mask){
    for(const x of xs)remove(x);
    if(score>initial)throw Error(JSON.stringify({n,profile,xs,initial,score,mask}));
    let lower=0,upper=0;
    for(const g of gained){
      const [a,b]=groups[lo[g]];
      const current=(a<lo[g]?1:0)|(hi[g]<b?2:0);
      if(((lower>>>a)&1) && (current&2) || ((upper>>>a)&1) && (current&1) || current===3 || current===0)
        throw Error(JSON.stringify({n,profile,xs,mask,conflict:[a,b,lo[g],hi[g]]}));
      if(current===1)lower|=1<<a;
      if(current===2)upper|=1<<a;
    }
    const ans=[score-initial,gained.size];
    for(let i=xs.length-1;i>=0;i--)restore(xs[i]);
    if(score!==initial||gained.size)throw Error('undo');
    return ans;
  }
  return {trueAt,run};
}
function enumerateOrbits(n,t,ons,fn){
  const m=1<<t, xs=new Int32Array(t);
  function rec(mask,left,offset){
    if(mask===m-1){
      const bits=((1<<left)-1)<<offset;
      for(let i=0;i<t;i++)xs[i]|=bits;
      let ok=true;
      for(let i=0;i<t&&ok;i++){
        if(!ons(xs[i])){ok=false;break;}
        for(let j=i+1;j<t;j++)if(xs[i]===xs[j]){ok=false;break;}
      }
      if(ok)fn([...xs]);
      for(let i=0;i<t;i++)xs[i]^=bits;
      return;
    }
    for(let q=0;q<=left;q++){
      const bits=((1<<q)-1)<<offset;
      for(let i=0;i<t;i++)if((mask>>>i)&1)xs[i]|=bits;
      rec(mask+1,left-q,offset+q);
      for(let i=0;i<t;i++)if((mask>>>i)&1)xs[i]^=bits;
    }
  }
  rec(0,n,0);
}
function rng(seed){let q=seed>>>0;return ()=>{q^=q<<13;q^=q>>>17;q^=q<<5;return q>>>0;};}
const phase=process.argv[2]||'exact', start=performance.now(), digest=crypto.createHash('sha256');
const cells=phase==='exact'?[[7,3],[8,3],[9,3],[10,3],[11,3],[8,4],[9,4]]:[[9,5],[10,5],[11,6],[12,6],[13,7],[14,7]];
for(const [n,t] of cells){
  const [best,words]=optima(n);
  let cases=0,ties=0,maxGain=-Infinity,gainful=0,maxNew=0;
  const rs=rng(0x515a|n<<16);
  for(const p of words){
    const o=oracle(n,p,best);
    function observe(xs){const [delta,g]=o.run(xs,p);cases++;ties+=delta===0;gainful+=g>0;maxGain=Math.max(maxGain,delta);maxNew=Math.max(maxNew,g);digest.update(n+':'+t+':'+p+':'+xs.join(',')+':'+delta+':'+g+'\n');}
    if(phase==='exact')enumerateOrbits(n,t,o.trueAt,observe);
    else{
      const allowed=Array.from({length:1<<n},(_,i)=>i).filter(o.trueAt);
      for(let j=0;j<3500;j++){
        const xs=new Set(), xt=allowed[rs()%allowed.length];
        let tries=0;
        while(xs.size<t){
          let candidate=allowed[rs()%allowed.length];
          if(tries++<36 && (j%3)!==0){
            candidate=xt^(1<<(rs()%n))^(1<<(rs()%n));
            if((j%3)===2)candidate^=1<<(rs()%n);
            if(!o.trueAt(candidate))continue;
          }
          xs.add(candidate);
        }
        observe([...xs]);
      }
    }
  }
  console.log(JSON.stringify({phase,n,t,best,profiles:words.length,cases,ties,maxGain,gainful,maxNew}));
}
console.log('SHA256 transcript',digest.digest('hex'),'SECONDS',((performance.now()-start)/1000).toFixed(3));
