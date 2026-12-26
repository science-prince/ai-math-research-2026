"use strict";
const {createHash}=require("node:crypto");
const limit=Number(process.argv[2]||1000000), extra=2000, st=Date.now();
if(!(limit>=200&&limit<40000000)) throw Error("bounds for exact JS integer arithmetic");
function primesSieve(N){const z=new Uint8Array(N+1), ps=[];for(let i=2;i<=N;++i)if(!z[i]){ps.push(i);if(i*i<=N)for(let j=i*i;j<=N;j+=i)z[j]=1}return ps;}
function inv(a,q){let t=0,u=1,r=q,s=a;while(s){let x=Math.floor(r/s);[t,u]=[u,t-x*u];[r,s]=[s,r-x*s];}if(r!==1)throw Error("nonunit");return (t+q)%q;}
const ps=primesSieve(limit+extra), min=101;
const mode=process.argv[3]||"integer";
const prefix=new Uint32Array(ps.length);
if(mode==="blocked"){
  const width=512;
  let prod=1n;
  for(let L=0;L<ps.length;L+=width){
   const R=Math.min(ps.length,L+width);
   let Q=1n;for(let i=L;i<R;i++)Q*=BigInt(ps[i]);
   let r=prod%Q;
   for(let i=L;i<R;i++){const q=BigInt(ps[i]);prefix[i]=Number(r%q);r=r*q%Q;}
   prod*=Q;
  }
}
if(mode==="tree"){
  const layers=[ps.map(BigInt)];
  while(layers.at(-1).length>1){const a=layers.at(-1),b=[];for(let i=0;i<a.length;i+=2)b.push(i+1<a.length?a[i]*a[i+1]:a[i]);layers.push(b);}
  function walk(j,k,r){if(j===0){prefix[k]=Number(r);return}const a=layers[j-1],i=2*k;walk(j-1,i,r%a[i]);if(i+1<a.length)walk(j-1,i+1,r*a[i]%a[i+1]);}
  walk(layers.length-1,0,1n);
}
const h=createHash("sha256"), buf=Buffer.alloc(28);
let prim=1n, cases=0, rows=0, survivorsQ1=0,maxSurvivorsQ1=0, maxNeed=0,maxOffset=0,maxQ1Offset=0,maxK=0, tests=0, treeGenerated=0, skip=0;
const hist={}, extremes=[], single=[], last={}, cutoffs={};
for(let j=0;j<ps.length&&ps[j]<=limit;j++){
 const p=ps[j];
 if(p>=min){
  let ks=[], offset=1, before=0,lastK=0;
  for(;j+offset<ps.length;++offset){
   const q=ps[j+offset], delta=q-p;
   if(q>=2*p-1)throw Error("witness-safety gate: "+p+" "+q);
   let c;
   if(mode==="integer") c=p*inv(Number(prim%BigInt(q)),q)%q;
   else {
    let a=p;
    for(let i=j;i<j+offset;i++)a=a*ps[i]%q;
    c=a*inv(prefix[j+offset],q)%q;
   }
   if(offset===1||mode==="tree"){
    const f=new Set;
    for(let s=1;s<=delta;s++){
     const k=c*inv(s,q)%q;
     if(k>0&&k<p) f.add(k);
     treeGenerated++;
    }
    if(offset===1){
     ks=[...f].sort((a,b)=>a-b);
     before=p-1;
     survivorsQ1+=ks.length;maxSurvivorsQ1=Math.max(maxSurvivorsQ1,ks.length);
     maxQ1Offset=Math.max(maxQ1Offset,delta);
     if(delta*delta<q){
      const B=q-c;
      let avoided=0;
      for(let s=1;s<=delta;s++)if(B%s===0&&B/s<=delta)avoided++;
      if(ks.length!==delta-avoided)throw Error("divisor sieve="+p);
      if(!ks.length&&(delta!==2||c!==q-2))throw Error("single-q classification");
     } else skip++;
    } else {
     before=ks.length;
     lastK=ks[0]||0;
     ks=ks.filter(k=>f.has(k));
    }
   } else {
    before=ks.length;
    lastK=ks[0]||0;
    ks=ks.filter(k=>{tests++;const s=c*inv(k,q)%q;return s>0&&s<=delta;});
   }
   if(!ks.length){
    if(offset===1&&single.length<20)single.push([p,q,c]);
    if(offset>maxNeed){maxNeed=offset;extremes.push([p,q,offset,before,lastK]);}
    if(q-p>maxOffset)maxOffset=q-p;
    hist[offset]=(hist[offset]||0)+1;last[offset]=[p,q,before,lastK];
    for(const [w,v] of [p,q,offset,before,lastK,ps[j+1]-p,ps[j+1]].entries())buf.writeUInt32LE(v,4*w);
    h.update(buf);break;
   }
  }
  if(ks.length||j+offset>=ps.length)throw Error("uncertified "+p);
  cases+=p-1;rows++;
  if(p===199||p===997||p===9973||p===99991||p===999983||p===9999991)cutoffs[p]={rows,cases,hist:{...hist}};
 }
 if(mode==="integer")prim*=BigInt(p);
}
console.log(JSON.stringify({mode,limit,rows,cases,hist,extremes,last,single,survivorsQ1,maxSurvivorsQ1,maxNeed,maxOffset,maxQ1Offset,checks:{tests,generated:treeGenerated,skip},cutoffs,digest:h.digest("hex"),seconds:(Date.now()-st)/1000},null,2));