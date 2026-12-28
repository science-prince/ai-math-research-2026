'use strict';
const assert=require('node:assert/strict');
const fac=[1n];for(let i=1;i<=512;i++)fac[i]=fac[i-1]*BigInt(i);
const weight=(n,abc)=>fac[n]/(fac[abc[0]]*fac[abc[1]]*fac[abc[2]]);
const bal=n=>[Math.floor(n/3),Math.floor((n+1)/3),Math.floor((n+2)/3)];
const norm=(n,abc)=>abc.reduce((q,x)=>q+(3*x-n)**2,0);
const dist=(a,b)=>a.reduce((q,x,i)=>q+Math.abs(x-b[i]),0);
let seed=0x09c8361f;
const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
const perm=abc=>Array.from(new Set([0,1,2].flatMap(i=>[0,1,2].filter(j=>j!==i)
 .map(j=>[abc[i],abc[j],abc[3-i-j]].join(','))))).map(s=>s.split(',').map(Number));
function closestByTransfer(X){
 let q=X.slice();
 while(Math.max(...q)-Math.min(...q)>1){q[q.indexOf(Math.max(...q))]--;q[q.indexOf(Math.min(...q))]++;}
 return q;
}
let cases=0,faces=0,lipschitz=0,resampling=0,zero=0,minEnergy=Infinity;
for(let k=1;k<=8;k++){
 const N=1<<k,M=N-1,K=3**k,pc=new Uint8Array(N);
 for(let t=1;t<N;t++)pc[t]=pc[t&(t-1)]+1;
 let c0=0,c1=0,c2=0,c3=0;
 for(let trial=0;trial<72;trial++){
  const n=420+3*k+trial%3,m=n-k,r=BigInt(Math.floor(m/3)),Mu=weight(m,bal(m)),MFull=weight(n,bal(n));
  let [a0,b0,c20]=bal(n);if(trial%3===1){[a0,c20]=[c20,a0];}
  assert.equal(a0+b0+c20,n);
  const opts=perm([a0,b0,c20]),maxNorm=norm(n,opts[0]),refNorm=norm(m,bal(m));
  const ga=[],gc=[];
  if(trial>=6){
   for(let i=0;i<trial%6;i++)ga.push([rng()&M,1+(rng()>>>27)%3]);
   for(let i=0;i<trial%5;i++)gc.push([rng()&M,1+(rng()>>>26)%4]);
  }
  const a=Array.from({length:N},(_,v)=>a0+(trial>=3&&trial<6&&v===0?-1:0)+
    ga.reduce((s,[u,x])=>s+((v&u)===u?x:0),0));
  const c=Array.from({length:N},(_,u)=>c20+
    gc.reduce((s,[v,x])=>s+((v&u)===u?x:0),0));
  let covA=0,covC=0,g=0,meanV=0;
  for(let x=0;x<N;x++){
   covA+=(2**pc[x])*a[x]*(3*pc[x]-2*k);
   covC+=(2**(k-pc[x]))*c[x]*(k-3*pc[x]);
  }
  assert(covA>=0&&covC>=0);
  if(k<=6||trial%17===0){
   let ra=0,rc=0;
   for(let x=0;x<N;x++)for(let y=0;y<N;y++){
    ra+=(2**(pc[x]+pc[y]))*Math.abs(a[x]-a[y]);
    rc+=(2**(2*k-pc[x]-pc[y]))*Math.abs(c[x]-c[y]);
   }
   assert(3*ra<=2*K*covA);assert(3*rc<=2*K*covC);resampling++;
  }
  const entries=[],ds=new Float64Array(opts.length);
  const cache=new Map();
  const w=(q)=>{let id=q[0]*(m+1)+q[2];if(!cache.has(id))cache.set(id,weight(m,q));return cache.get(id);};
  let real=0n;
  for(let u=0;u<N;u++)for(let d=M^u;;d=(d-1)&(M^u)){
   const v=u|d,sp=[k-pc[v],pc[d],pc[u]],X=[a[v],n-a[v]-c[u],c[u]];
   const gx=norm(n,X)-maxNorm;assert(gx>=0);g+=gx;
   assert(9*dist(X,closestByTransfer(X))<=gx);
   opts.forEach((p,i)=>{ds[i]+=dist(X,p);});
   const q=X.map((x,i)=>x-sp[i]);meanV+=norm(m,q)-refNorm;
   real+=w(q);entries.push([sp,X,q]);if(!d)break;
  }
  assert.equal(entries.length,K);
  const H9K=g+9*(covA+covC),chosen=opts[ds.indexOf(Math.min(...ds))];
  assert(27*Math.min(...ds)<=7*H9K);
  let D1=0,D2=0,ideal=0n,idealV=0;
  for(let [sp,X,q] of entries){
   const ell=dist(X,chosen),q2=chosen.map((x,i)=>x-sp[i]);D1+=ell;D2+=ell*ell;
   ideal+=w(q2);idealV+=norm(m,q2)-refNorm;
   if(trial%11!==0)continue;
   q=q.slice();let steps=0;
   while(q.some((v,i)=>v!==q2[i])){
    const i=q.findIndex((v,t)=>v<q2[t]),j=q.findIndex((v,t)=>v>q2[t]);
    assert(i>=0&&j>=0);
    const z=q.slice(),v0=w(q);z[i]++;z[j]--;
    const v1=w(z),s=BigInt(q[j]-q[i]-1),den=BigInt(q[i]+1);
    assert.equal(((v1-v0)*r-s*Mu)*den,s*(v0*r-Mu*den));
    q=z;++steps;
   }
   assert.equal(2*steps,ell);lipschitz+=steps;c2+=steps;
  }
  assert.equal(D1,Math.min(...ds));
  assert(3*D2<=g+12*D1);
  assert.equal(meanV-idealV,H9K);
  assert.equal(ideal,MFull);
  if(!H9K){assert.equal(D1,0);assert.equal(real,ideal);zero++;c3++;}
  else {assert(H9K>=18);assert(real<ideal);minEnergy=Math.min(minEnergy,H9K);}
  ++cases;c0++;faces+=K;c1+=K;
 }
 console.log('k='+k+' exactEnergyCases='+c0+' exactFaceShapes='+c1+' stepIdentities='+c2+' zeroPenalty='+c3);
}
console.log('TOTAL cases='+cases+' shapes='+faces+' productResampling='+resampling+
 ' exactRemainderSteps='+lipschitz+' balancedCases='+zero+' minimumScaledGap='+minEnergy+' violations=0');
