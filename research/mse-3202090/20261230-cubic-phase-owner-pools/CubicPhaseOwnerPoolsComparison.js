
"use strict";
// Bounded performance comparison in two duplicate, already covered slices.
const assert=require("node:assert/strict");
const P=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,6983776800];
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function factors(d){const ps=[];for(let p=2;p*p<=d;p++)if(d%p===0){ps.push(p);while(d%p===0)d/=p;}if(d>1)ps.push(d);return ps;}
function primeList(n){const bits=new Uint8Array(n+1),a=[];for(let p=2;p<=n;p++)if(!bits[p]){a.push(p);if(p*p<=n)for(let i=p*p;i<=n;i+=p)bits[i]=1;}return a;}
const groups=P.map(()=>[]),im=new Map(),fs=new Map(),pref=[];
for(const l of primeList(5000))if(l>=5){
 const k=P.findIndex(d=>d%(l-1)===0);if(k<0)continue;
 const a=new Uint8Array(l);for(let i=0;i<l;i++)a[i*(i-1)*(i+1)%l]=1;
 groups[k].push(l);im.set(l,a);fs.set(l,factors(l-1));if(l<=197&&!a[2])pref.push(l);
}
function pow(x,n,l){let b=1;while(n){if(n%2)b=b*x%l;x=x*x%l;n=Math.floor(n/2);}return b;}
function orders(q){
 const data=new Map();let entries=0;
 for(const l of groups.flat()){
  const x=q%l;if(!x){data.set(l,[1,new Uint8Array([1]),1]);continue;}
  const image=im.get(l);let d=l-1;
  for(const f of fs.get(l))while(d%f===0&&pow(x,d/f,l)===1)d/=f;
  const v=new Uint8Array(d);let n=0,a=1;
  for(let r=0;r<d;r++){v[r]=image[(a+l-x)%l];n+=v[r];a=a*x%l;}
  assert.equal(a,1);data.set(l,[d,v,n]);entries+=d;
 }
 return [data,entries];
}

const Es=Array.from({length:120},(_,e)=>e).filter(e=>e%6===2||e%6===4);
const EsSet=new Set(Es), all=groups.flat(), Home=25, Stride=24;
function mono(width){return (1n<<BigInt(width))-1n;}
function tile2(l,p,fuel) {
 let j=l, t=p;
 for(let k=0;k<fuel;k++,j*=2)t|=t<<BigInt(j);
 return t;
}
function fuel(l,n){let k=0;while(l<n){l*=2;k++}return k;}
function shifted(row,l,J,w) {
 const r=J%l;
 return (tile2(l,row,fuel(l,w+r))>>BigInt(r))&mono(w);
}
function phaseSeeds() {
 const t0=performance.now(), seeds=new Map();let nRows=0,nBits=0, nz=0;
 for(const l of all) {
    const image=im.get(l), seed=Es.map(()=>0n);
    for(let j=0;j<l;j++) {
      const a=(Home+Stride*j)%l;if(!a)continue;
      const base=pow(a,120,l), cyc=[1,base,base*base%l,base*base%l*base%l];
      if(!cyc.slice(1).includes(1))continue;
      for(let i=0;i<Es.length;i++){
        const e=Es[i], ae=pow(a,e,l);
        for(let h=1;h<=3;h++)if(cyc[h]===1){
          let hits=0;for(let k=0;k<h;k++) hits|=image[(ae*cyc[k]%l+l-a)%l];
          if(!hits){seed[i]|=1n<<BigInt(j);nz++;break;}
        }
      }
    }
    nRows+=seed.filter(x=>x!==0n).length;nBits+=l*Es.length;
    seeds.set(l,seed);
 }
 return {seeds,nRows,nBits,nz,precomputeMs:performance.now()-t0};
}

const crypto=require("node:crypto");
const old=phaseSeeds();


const alias=new Map();
let btotal=0,ctotal=0,globalBaseline=0,globalCache=0,repeatLow=0,univNonzero=0;
const windows=392;
for(const [ell,pre] of old.seeds){
 const table=new Map();let common=pre[0];
 for(let e=0;e<pre.length;e++){
  const seed=pre[e];common&=seed;if(seed===0n)continue;
  if(!table.has(seed))table.set(seed,[]);
  table.get(seed).push(e);
  btotal++;
 }
 if(common)univNonzero++;
 alias.set(ell,[...table]);ctotal+=table.size;
 globalBaseline+=pre.filter(seed=>seed!==0n).length*windows;
 globalCache+=table.size*Math.min(windows,ell);
 if(ell<=61)repeatLow+=table.size*(windows-ell);
}
function direct(J,w){
 const out=Es.map(()=>0n);
 for(const [ell,phases] of old.seeds)for(let e=0;e<phases.length;e++){
  if(phases[e]) out[e]|=shifted(phases[e],ell,J,w);
 }
 return out;
}
function share(J,w){
 const out=Es.map(()=>0n);
 for(const [ell,groups] of alias)for(const [seed,es] of groups){
  const t=shifted(seed,ell,J,w);
  for(const e of es)out[e]|=t;
 }
 return out;
}
function median(a){return a.slice().sort((x,y)=>x-y)[Math.floor(a.length/2)];}

const poolSets=new Map();let encRows=0;
for(const [ell,groups] of alias)for(const [seed,e] of groups){
 const mask=e.reduce((B,x)=>B|(1n<<BigInt(x)),0n);
 if(!poolSets.has(mask))poolSets.set(mask,[]);
 poolSets.get(mask).push([ell,seed]);encRows++;
}
const indices=(mask)=>Es.map((_,i)=>i).filter(i=>((mask>>BigInt(i))&1n)===1n);
const pools=[...poolSets].map(([E,xs])=>[indices(E),xs]);
const memberships=pools.reduce((s,[E])=>s+E.length,0);
const nGroupsMultiple=pools.filter(([,x])=>x.length>1).length;
function pooled(J,w){
 const out=Es.map(()=>0n);
 for(const [es,seeds] of pools){
  let m=0n;
  for(const [ell,s] of seeds)m|=shifted(s,ell,J,w);
  for(const e of es)out[e]|=m;
 }
 return out;
}
const engines=[direct,share,pooled];
const origins=[0,1024,4096409,6513245,12781369];
const rows=[];
for(const width of [64,1024,32768]){
 const samples=engines.map(()=>[]);
 const audit=[];
 for(let lap=0;lap<3;lap++)for(let u=0;u<origins.length;u++){
  const rs=[];
  for(let s=0;s<3;s++){const i=(s+lap+u)%3;
   const t=performance.now();
   rs[i]=engines[i](origins[u],width);
   samples[i].push(performance.now()-t);
  }
  assert.deepEqual(rs[0],rs[1]);assert.deepEqual(rs[0],rs[2]);
  if(lap===0)audit.push(...rs[0].map(b=>b.toString(16)));
 }
 rows.push({width,tripleWindows:15,exactMasksEach:600,mediansMs:samples.map(median),
  digest:require("node:crypto").createHash("sha256").update(audit.join(",")).digest("hex")});
}
console.log(JSON.stringify({moduli:alias.size,btotal,ctotal,globalBaseline,windowLocalDictionary:ctotal*windows,
 periodReuseDictionary:globalCache,univNonzero,distinctPhaseMasks:poolSets.size,nGroupsMultiple,memberships,
 groupORsWithoutFirst:encRows-poolSets.size,postExpansionORs:memberships,
 sumORsOptimized:encRows-poolSets.size+memberships,
 rows,scope:"exact periodic phase-mask equality; no primality, new interval, or Lean runtime claim"}));
