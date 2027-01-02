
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
function factorsMask(q0, J,w) {
 const ps=primeList(Math.floor(Math.sqrt(q0+Stride*(w-1)))).filter(x=>x>=5);
 let mask=0n;
 for(const l of ps) {
    let d=0;while((l*d-Home)%Stride!==0)d++;
    const j=(((l*d-Home)/Stride)%l+l)%l;
    let row=shifted(1n<<BigInt(j),l,J,w);
    if(l>=q0 && (l-q0)%Stride===0 && (l-q0)/Stride<w) {
      // Remove the single q=l lane, if present. No q<l can be a
      // positive multiple of l, since the pilot has q>=25.
      const i=(l-q0)/Stride;
      assert.equal((row>>BigInt(i))&1n,1n);
      row^=1n<<BigInt(i);
    }
    mask|=row;
 }
 return {mask,ps};
}
function ref(q0,w,ps) {
 const before=Es.map(()=>0n), after=Es.map(()=>0n);
 for(let j=0;j<w;j++){
  const q=q0+Stride*j, comp=ps.some(p=>p<q&&q%p===0);
  const a=orders(q)[0];
  for(let i=0;i<Es.length;i++){
    const e=Es[i];
    let ok=true;
    for(const [d,pass] of a.values()){
      const g=gcd(120,d),r=e%g;
      if(d/g>3)continue;
      let any=false;for(let m=r;m<d;m+=g)if(pass[m]){any=true;break;}
      if(!any){ok=false;break;}
    }
    if(ok){before[i]|=1n<<BigInt(j);if(!comp)after[i]|=1n<<BigInt(j);}
  }
 }
 return {before,after};
}
function pop(x){let n=0;for(const s of x.toString(16))n+=([0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][Number.parseInt(s,16)]);return n;}
function digest(xs){
 let h=0xcbf29ce484222325n;
 for(const x of xs)for(const c of x.toString(16)+";")h=BigInt.asUintN(64,(h^BigInt(c.charCodeAt(0)))*0x100000001b3n);
 return h.toString(16).padStart(16,"0");
}

function liftConstraints(q,e){
 const orig=orders(q)[0],cs=[];
 for(const [l,[d,a]] of orig){
   const h=d/gcd(d,120), bb=new Uint8Array(h), on=[];
   for(let k=0;k<h;k++)if(a[(e+120*k)%d]){bb[k]=1;on.push(k);}
   if(on.length!==h){
     const pr=new Map();
     function projection(b){
       if(pr.has(b))return pr.get(b);
       let m=0n;for(const j of on)m|=1n<<BigInt(j%b);
       pr.set(b,m);return m;
     }
     cs.push({l,h,bb,on,projection});
   }
 }
 return cs;
}
function pairVeto(cs){
 let best=null;
 for(let i=0;i<cs.length;i++)for(let j=i+1;j<cs.length;j++){
  const a=cs[i],b=cs[j],g=gcd(a.h,b.h);
  if(g>1 && a.h+b.h<(best?.steps??Infinity) && (a.projection(g)&b.projection(g))===0n)best={ls:[a.l,b.l],hs:[a.h,b.h],steps:a.h+b.h,g};
 }
 return best;
}
function greedy(cs,budget=12000){
 let H=1,A=[0];const used=[],Hs=[];let evals=0,optim=0;
 while(A.length){
  let best=null;
  for(const c of cs){
   if(used.includes(c.l))continue;
   const L=H/gcd(H,c.h)*c.h;
   if(L>budget)continue;
   const V=[];let visits=0;
   for(let v=0;v<L;v+=H)for(const a of A){visits++;if(c.bb[(a+v)%c.h])V.push(a+v);}
   if(!best||V.length*best.L<best.V.length*L||V.length*best.L===best.V.length*L&&L<best.L)best={c,V,L,visits};
   if(V.length===0&&L===H)break;
  }
  if(!best||best.V.length*H===A.length*best.L)return null;
  A=best.V;H=best.L;used.push(best.c.l);Hs.push(best.c.h);evals+=best.visits;
  if(!A.length)return {ls:used,hs:Hs,H,steps:Hs.reduce((a,b)=>a+b,0),visits:evals};
 }
 return null;
}

const limits=[2,3,4,6,9,12,24,60,5000];
function sharedProjection(q,e){
 const cs=liftConstraints(q,e).sort((a,b)=>a.h-b.h), masks=new Map();
 const allowedGs=new Set([2,3,5,7,11,13]);
 function verify(a,g,j){
   assert.equal(a.h%g,0);
   assert.equal(pow(q%a.l,120*a.h,a.l),1);
   for(let k=j;k<a.h;k+=g)
     assert.equal(im.get(a.l)[(pow(q%a.l,e+120*k,a.l)+a.l-q%a.l)%a.l],0);
 }
 for(const a of cs){
   if(!a.on.length){verify(a,1,0);return {h:a.h,g:1,entries:a.h,aux:1};}
   const H=a.h;
   for(const g of allowedGs)if(H%g===0){
    let prior=masks.get(g);
    if(!prior){prior={mask:Wmask(g),source:Array.from({length:g},()=>null)};masks.set(g,prior);}
    const local=a.projection(g), cut=prior.mask&(Wmask(g)^local);
    for(let j=0;j<g;j++)if(bit(cut,j))prior.source[j]=a;
    prior.mask&=local;
    if(!prior.mask){
      let entries=0;
      for(let j=0;j<g;j++){const b=prior.source[j];assert.ok(b);verify(b,g,j);entries+=b.h/g;}
      return {h:H,g,entries,aux:new Set(prior.source).size,xs:prior.source.map(a=>[a.l,a.h])};
    }
   }
 }
 return null;
}
function bit(x,j){return ((x>>BigInt(j))&1n)===1n;}
function Wmask(g){return (1n<<BigInt(g))-1n;}

const Index=new Map(all.map((l,i)=>[l,i]));
function powFuel(l,w,j){let k=0;i:while(l*(2**k)<w+j%l)k++;return k;}
function firstVeto(q,e,dt){
 let win=null;for(const [l,[d,pass]] of dt){
   const h=d/gcd(d,120);
   if(h>3)continue;
   let ok=false;for(let k=0;k<h;k++)if(pass[(e+120*k)%d]){ok=true;break;}
   if(ok)continue;
   const cost=h*l;
   if(!win||cost<win[2])win=[l,h,cost];
 }
 return win;
}
const fallbackPrimes=primeList(1000);
function trialDiv(q){
 for(const d of fallbackPrimes){if(d*d>q)return 0;if(q%d===0)return d;}
 throw Error("profile unsupported");
}
function generate(J,w) {
 const factors=Array.from({length:w},(_,j)=>trialDiv(25+24*(J+j))), map=new Map(), residual=[];
 const dt=factors.map((d,j)=>d?null:orders(25+24*(J+j))[0]);
 let rejected=0, prime=factors.filter(d=>!d).length,witnessEntries=0;
 for(const e of Es)for(let j=0;j<w;j++)if(dt[j]){
  const q=25+24*(J+j), ans=firstVeto(q,e,dt[j]);
  if(ans) {
   const [l,h]=ans, a=(J+j)%l, id=e+":"+l;
   if(!map.has(id))map.set(id,{e,l,fuel:powFuel(l,w,J),w:new Map()});
   const R=map.get(id);if(!R.w.has(a)||R.w.get(a)>h)R.w.set(a,h);
   rejected++;
  } else {
    const r=sharedProjection(q,e);
    assert.ok(r&&r.xs&&r.g>0);
    residual.push({e,j,q,g:r.g,ws:r.xs});
    witnessEntries+=r.entries;
  }
 }
 const rows=[...map.values()].map(r=>({...r,w:[...r.w].sort((a,b)=>a[0]-b[0])}));
 const mm=new Map(Es.map(e=>[e,0n]));
 for(const {e,l,fuel,w:ws} of rows) {
    let u=0n;
    for(const [a,h] of ws){
      const q=25+24*a;
      assert.equal(pow(q%l,120*h,l),1);
      for(let k=0;k<h;k++)assert.equal(im.get(l)[(pow(q%l,e+120*k,l)+l-q%l)%l],0);
      u|=1n<<BigInt(a);
    }
    assert.equal(shifted(u,l,J,w),(tile2(l,u,fuel)>>BigInt(J%l))&mono(w));
    mm.set(e,mm.get(e)|shifted(u,l,J,w));
 }
 const pos=Es.flatMap(e=>Array.from({length:w},(_,j)=>j).filter(j=>!factors[j]&&!bit(mm.get(e),j)).map(j=>[e,j]));
 assert.deepEqual(pos,residual.map(r=>[r.e,r.j]));
 function words(data,delim=","){
  const perLine=12;
  return Array.from({length:Math.ceil(data.length/perLine)},(_,i)=>data.slice(i*perLine,(i+1)*perLine).join(delim)).join(delim+"\n  ");
 }
 const rowsLean=rows.map(R=>"⟨"+R.e+","+R.l+","+R.fuel+",["+R.w.map(([a,h])=>"("+a+","+h+")").join(",")+"]⟩");
 const tailLean=residual.map(R=>"⟨"+R.g+",#["+R.ws.map(([l,h])=>"⟨"+l+","+h+"⟩").join(",")+"]⟩");
 const grouped=Array.from({length:120},(_,e)=>"["+rowsLean.filter((_,i)=>rows[i].e===e).join(",")+"]");
 const lean=[
   "def rowsNext256 : Array (List PhaseRow) := #[\n  "+words(grouped)+"]",
   "def factorsNext256 : Array Nat := #[\n  "+words(factors)+"]",
   "def tailNext256 : List CoverCert := [\n  "+words(tailLean)+"]"
 ].join("\n\n");
 return {J,w,prime,composite:w-prime,rejectedByRows:rejected,phaseRows:rows.length,
   witnessRows:rows.reduce((a,b)=>a+b.w.length,0),witnessEntries,
   tail:residual.length,last:25+24*(J+w-1),lean};
}
console.log(JSON.stringify([generate(256,256)]));
