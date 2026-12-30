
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
let phasesOut=0,wards=0,cosetTerms=0,oldTerms=0,visited=0,deltaHist={},tripleHist={};
const t=performance.now(),digest=crypto.createHash("sha256");
const samples=[];
for(const l of all){
 const image=im.get(l),out=Es.map(()=>0n);
 for(let lane=0;lane<l;lane++){
    const q=(Home+Stride*lane)%l;if(!q)continue;
    const B=pow(q,120,l);
    let h=0,powB=1;
    for(let i=1;i<=3;i++){powB=powB*B%l;if(powB===1){h=i;break;}}
    if(h===0)continue;
    visited++;
    let ord=1,power=q;
    while(power!==1){power=power*q%l;ord++;assert.ok(ord<l);}
    const delta=gcd(ord,120), step=pow(q,delta,l);
    assert.equal(ord,delta*h);assert.equal(pow(step,h,l),1);
    const seen=new Set(Es.map(e=>e%delta));
    deltaHist[delta]=(deltaHist[delta]||0)+1;
    for(const r of seen){
      let s=pow(q,r,l),isBad=true;
      for(let j=0;j<h;j++){
       if(image[(s+l-q)%l]){isBad=false;break;}
       s=s*step%l;
      }
      if(!isBad)continue;
      const members=[];
      for(let i=0;i<Es.length;i++)if(Es[i]%delta===r){out[i]|=1n<<BigInt(lane);members.push(Es[i]);}
      assert.ok(members.length);
      wards++;cosetTerms+=h;oldTerms+=members.length*h;phasesOut+=members.length;
      tripleHist[h]=(tripleHist[h]||0)+1;
      if(l<=19 && samples.length<32)samples.push({l,lane,q,delta,r,h, members:members.length});
      digest.update(JSON.stringify([l,lane,delta,r,h]));
    }
 }
 for(let i=0;i<Es.length;i++)assert.equal(out[i],old.seeds.get(l)[i]);
}
assert.equal(phasesOut,old.nz);
console.log(JSON.stringify({moduli:all.length,provedOnlyAsComputation:true,nOld:phasesOut,nCompressed:wards,oldLocalChecks:oldTerms,compressedLocalChecks:cosetTerms,goodLanePowerCount:visited,deltaHist,tripleHist,digest:digest.digest("hex"),exactEveryMask:true,ms:performance.now()-t}));
console.log(JSON.stringify(samples));
