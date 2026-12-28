'use strict';
// Direct ternary faces; exact common integer denominators and BigInt vertex masks.
// Number of inputs is small for n<=4, and all truth tables are enumerated there.
const assert=require('node:assert/strict');
let seed=0x09c9363d;
function rng() { seed^=seed<<13; seed^=seed>>>17; seed^=seed<<5; return seed>>>0; }
function pop(x) { let s=0; while(x){x&=x-1;s++;} return s; }
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function comb(n,k){let v=1;for(let j=1;j<=k;j++)v=v*(n-j+1)/j;return v;}
for (let n=1;n<=7;n++) {
  const N=1<<n, ALL=(1n<<BigInt(N))-1n, axes=N-1;
  const single=Array.from({length:N},(_,x)=>1n<<BigInt(x));
  const km=Array.from({length:n+1},(_,s)=>(1<<s)*comb(n,s));
  const D=km.reduce((d,k)=>d*k/gcd(d,k),1);
  const ternary=3**n;
  const allfaces=Array.from({length:ternary},(_,id)=>{
    let t=id, coord=0, val=0;
    const parents=[];
    for(let i=0;i<n;i++){const b=t%3;t=(t-b)/3;if(b){ coord|=1<<i;if(b===2)val|=1<<i;parents.push([i,id-b*3**i]);}}
    let vertices=0n;
    for(let x=0;x<N;x++)if((x&coord)===val)vertices|=single[x];
    return {id,coord,val,parents,vertices,rank:pop(coord)};
  });
  const orders=[];
  function order(a,p){
    if(p.length===n){orders.push(p);return;}
    for(let i=0;i<n;i++)if(!(a&(1<<i)))order(a|(1<<i),[...p,i]);
  }
  order(0,[]);
  // For any order and fixed-coordinate set, identify its final literal if it is a prefix.
  const ctrls=orders.map(p=>{
    const ctl=new Int8Array(N).fill(-1); let a=0;
    for(const i of p){ a|=1<<i;ctl[a]=i;} return ctl;
  });
  const parity=single.reduce((m,v,x)=>pop(x)%2===0?m|v:m,0n);
  const structured=new Map();
  function save(h,tag){if(!structured.has(h))structured.set(h,tag);}
  save(0n,'full');save(ALL,'empty');
  for(let x=0;x<N;x++){save(single[x],'singleton');if(n>=2)save(single[x]|single[x^axes],'antipodal');}
  save(parity,'parity');save(parity^ALL,'parity');
  const equalH=new Set(Array.from(structured).filter(([,t])=>['singleton','antipodal','parity'].includes(t)).map(([h])=>h));
  if(n>4) {
    for(let x=0;x<N;x++){
      save(parity^single[x],'parity_one_edit'); save(parity^ALL^single[x],'parity_one_edit');
      for(let i=0;i<n;i++)save(single[x]|single[x^(1<<i)],'edge_pair');
    }
    for(let trial=0;trial<768;trial++){
      let h=0n;
      const p=(trial%128)+1;
      for(let x=0;x<N;x++)if(rng()%130<p)h|=single[x];
      save(h,'sample');
    }
  }
  let tables=0,equalities=0,orderTests=0,fibers=0,maxStrict=0,maxPrimes=0;
  function audit(H){
    tables++;
    const F=H^ALL;
    if(H===0n) {
      assert.equal(allfaces.filter(q=>(q.vertices&F)===q.vertices&&!q.parents.some(([,id])=>(allfaces[id].vertices&F)===allfaces[id].vertices)).length,1);
      return;
    }
    const contains=q=>(q.vertices&H)===0n;
    const primes=allfaces.filter(q=>contains(q)&&!q.parents.some(([,id])=>contains(allfaces[id])));
    maxPrimes=Math.max(maxPrimes,primes.length);
    const weight=primes.reduce((s,q)=>s+D/km[q.rank],0);
    assert(2*weight<=D);
    const eq=2*weight===D;
    assert.equal(eq,equalH.has(H),'equality class mismatch');
    equalities+=Number(eq);
    if(!eq)maxStrict=Math.max(maxStrict,weight);

    // Separately compute actual prefix parents and check the pointwise partition equivalence.
    // All orders for exhaustive dimensions and structured equalities; representative samples otherwise.
    const use=n<=4||eq?ctrls:Array.from({length:16},(_,i)=>ctrls[i===0?0:rng()%ctrls.length]);
    let partition=true;
    for(const ctl of use){
      let seen=0n;
      for(const q of primes){
        const last=ctl[q.coord];
        if(last<0) continue;
        const id=q.parents.find(([i])=>i===last)[1];
        const block=allfaces[id].vertices;
        assert.equal(seen&block,0n,'parent overlap');
        seen|=block;
      }
      if(seen!==ALL)partition=false;
      orderTests++;
    }
    if(n<=4||eq)assert.equal(partition,eq);

    // Independently enumerate all agreement fibers for equality hole tables.
    if(eq){
      const holes=single.map((b,x)=>(b&H)!==0n?x:-1).filter(x=>x>=0);
      for(const y of holes){
        const stats=Array.from({length:N},(_,s)=>{
          const agreement=holes.filter(z=>((y^z)&s)===0);
          let cl=axes;
          for(const z of agreement)cl&=axes^(y^z);
          return [s,agreement.length,cl];
        });
        const t=Math.min(...stats.filter(([,k])=>k===1).map(([s])=>pop(s)));
        assert(t<n);
        for(const [s,k,cl] of stats){
          fibers++;
          assert.equal(k===1,pop(s)>=t);
          if(k!==1)assert.equal(cl,s);
          if(t>0&&pop(s)===t-1)assert.equal(k,2);
        }
      }
    }
  }
  if(n<=4)for(let h=0;h<(1<<N);h++)audit(BigInt(h));
  else for(const h of structured.keys())audit(h);
  assert.equal(equalities,equalH.size);
  if(n<=4)assert.equal(tables,2**N);
  console.log(JSON.stringify({n,tables,equalities,orderTests,fibers,D,maxStrict,maxPrimes}));
}
console.log('HALF_LUBELL_EQUALITY_EXACT_REPLAY_PASS');
