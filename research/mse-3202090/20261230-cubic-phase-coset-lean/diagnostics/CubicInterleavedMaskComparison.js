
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
const SS=phaseSeeds();
const solid=[], joined=new Map(), directly=new Map();
for(const [l,s] of SS.seeds) {
  const row=new Uint32Array(l*2); let v=0n;
  for(let i=0;i<s.length;i++) {
    if(s[i]) solid.push([l,i,s[i]]);
    let val=s[i],a=0; 
    for(const c of val.toString(2).split("").reverse()){
      if(c==="1") {v|=1n<<BigInt(64*a+i);row[2*a+(i>=32?1:0)]|=1<<(i%32);}
      a++;
    }
  }
  joined.set(l,v);
  directly.set(l,row);
}
assert.equal(solid.length,SS.nRows);
function one(J,w) {
 const arr=Array(40).fill(0n);
 for(const [l,i,p] of solid)arr[i]|=shifted(p,l,J,w);
 return arr;
}
function fold(J,w){
 let v=0n;for(const [l,p] of joined)if(p)
  v|=shifted(p,64*l,64*J,64*w);
 return v;
}
function hexWord(x,w){return x.toString(16).padStart(w,"0");}
function parts(x,w){const h=hexWord(x,w*16);const data=new Uint32Array(w*2);
 for(let j=0;j<2*w;j++){const end=h.length-8*j;data[j]=parseInt(h.slice(end-8,end),16);}
 return data;
}
function exact(J,w,allOut,p) {
 const mem=parts(p,w);
 const ss=allOut.map(a=>hexWord(a,Math.ceil(w/4)).split("").reverse().map(h=>parseInt(h,16)));
 for(let j=0;j<w;j++){
   let b0=0,b1=0;
   for(let i=0;i<40;i++)if((ss[i][j>>>2]>>>(j%4))&1)
    {if(i<32)b0|=1<<i;else b1|=1<<(i-32);}
   assert.equal(b0>>>0,mem[2*j]);
   assert.equal(b1>>>0,mem[2*j+1]);
   if(j===0||j===w-1||j%79===5){
    let s0=0,s1=0;
    for(const [l,r] of directly){const k=(J+j)%l;s0|=r[k*2];s1|=r[k*2+1];}
    assert.equal(s0>>>0,mem[2*j]);assert.equal(s1>>>0,mem[2*j+1]);
   }
 }
 return crypto.createHash("sha256").update(hexWord(p,w*16)).digest("hex");
}
function timed(fn,J,w) {
 const ts=[];let o;
 for(let r=0;r<5;r++){
  const t=performance.now();o=fn(J,w);ts.push(performance.now()-t);
 }
 return [ts.sort((a,b)=>a-b)[2],o];
}
console.log(JSON.stringify({kind:"table",moduli:joined.size,nonempty:[...joined.values()].filter(a=>a!==0n).length,
  scalarNonempty:solid.length,scalarWitnesses:SS.nz,precomputeMs:SS.precomputeMs,note:"fixed seeds; timings exclude constructing/verifying them"}));
for(const [J,w] of [[(307522321-25)/24,64],[0,512],[6023417,4096],[7205545,32768]]){
 const [a,A]=timed(one,J,w),[b,B]=timed(fold,J,w),sha=exact(J,w,A,B);
 let nb=0;for(const r of A) for(const v of r.toString(2)) if(v==="1")nb++;
 console.log(JSON.stringify({J,w,bits:40*w,rejectedOnlyByLocalRows:nb,scalarMs:a,packedMs:b,exact:true,sha}));
}
