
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


const Max=Number(process.argv[1]||"61");
assert.ok(Max>=19&&Max<=197);
const J=12813429,w=64, L=[];
const ds=(l)=>{
 let n=0;while(l*Math.pow(2,n)<l+w)n++;return n;
};
const dense=phaseSeeds();
const A=Array(40).fill(0n);
for(const l of all.filter(x=>x<=Max)){
 const image=im.get(l),claims=[];let word=0n;
 for(let z=0;z<l;z++)if(image[z])word|=1n<<BigInt(z);
 for(let j=0;j<l;j++){
  const q=(Home+Stride*j)%l;if(!q)continue;
  let d=l-1;
  for(const f of fs.get(l))while(d%f===0&&pow(q,d/f,l)===1)d/=f;
  const delta=gcd(d,120),h=d/delta;
  if(h>3)continue;
  const residues=new Set(Es.map(e=>e%delta));
  for(const r of residues){
   let good=true;
   for(let k=0;k<h;k++)if(image[(pow(q,r+delta*k,l)+l-q)%l]){good=false;break;}
   if(good)claims.push([j,delta,r,h]);
  }
 }
 if(claims.length) L.push({l,fuel:ds(l),hex:word.toString(16),claims});
 for(let i=0;i<Es.length;i++){
  const O=dense.seeds.get(l)[i];
  let C=0n;for(const [j,d,r] of claims)if(Es[i]%d===r)C|=1n<<BigInt(j);
  assert.equal(O,C);
  A[i]|=shifted(O,l,J,w);
 }
}
const lit=L.map(({l,fuel,claims})=>"⟨"+l+","+fuel+",["+claims.map(xs=>"⟨"+xs.join(",")+"⟩").join(",")+"]⟩").join(",\n ");
const ct=L.map(({l,hex})=>"⟨"+l+", 0x"+hex+"⟩").join(",");
const soln=A.map(w=>"0x"+w.toString(16)).join(",");
console.log(JSON.stringify({J,w,moduli:L.length,claims:L.reduce((a,b)=>a+b.claims.length,0),
 originalExpanded:L.reduce((a,b)=>a+b.claims.reduce((s,[j,d,r])=>s+Es.filter(e=>e%d===r).length,0),0),
 localChecks:L.reduce((t,a)=>t+a.claims.reduce((s,x)=>s+x[3],0),0),
 new:["def benchmarkClaims : List Row := [\n "+lit+"]",
   "def benchmarkCache : List Entry := ["+ct+"]",
   "def want : List Nat := ["+soln+"]"].join("\n")
}));
