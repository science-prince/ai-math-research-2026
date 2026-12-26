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

const hist = {lessP:0,lessP2:0,lessP3:0}, ex=[], narrow=[], veryRare=[];
let rows=0,minRatio=Infinity, maxRatio=0, minRatioRow,maxRatioRow, combos=0,countDuplicate=0,tryLarge=0;
const h=createHash("sha256"), b=Buffer.alloc(32);
const mod=(a,q)=>(a%q+q)%q;
function candidate(p,j,off){
 const q=ps[j+off],d=q-p; if(q>=2*p-1)throw Error("unsafe");
 let a=p;for(let l=j;l<j+off;l++)a=a*ps[l]%q;
 const C=a*inv(prefix[j+off],q)%q;
 const miss=[0];for(let x=1;x<=d;x++)miss.push(C*inv(x,q)%q);
 if(new Set(miss).size!==miss.length)throw Error("duplicated residue"); 
 return [q,C,miss];
}
for(let j=0;j<ps.length&&ps[j]<=limit;j++){
  const p=ps[j];if(p<101)continue;
  const A=candidate(p,j,1),B=candidate(p,j,2),C=candidate(p,j,3);
  const [a,b1,c]=[A[0],B[0],C[0]], Q=a*b1*c, Q0=a*b1;
  if(!Number.isSafeInteger(Q*2))throw Error("arithmetic range");
  const Qrev=c*b1,u=inv(c%b1,b1),v=inv(Qrev%a,a);
  let min=Infinity, rr,nLess=0;
  for(const t of C[2])for(const y of B[2]){
    const z=t+c*mod((y-t)*u,b1);
    for(const x of A[2]){
      ++combos;
      let k=z+Qrev*mod(mod(x-z,a)*v,a);
      if(!k)k=Q;
      if(k%p===0)k+=Q;
      if(k<p*p)++nLess;
      if(k<min){min=k;rr=[x,y,t];}
    }
  }
  if(min%p===0||min%a!==rr[0]||min%b1!==rr[1]||min%c!==rr[2])throw Error("bad CRT");
  if(min<p)hist.lessP++;if(min<p*p)hist.lessP2++;if(min<p*p*p)hist.lessP3++;
  const ratio=min/(p*p);
  if(ratio<minRatio){minRatio=ratio;minRatioRow=[p,min,Q,rr,nLess];}
  if(ratio>maxRatio){maxRatio=ratio;maxRatioRow=[p,min,Q,rr,nLess];}
  if(min<p*p&&p>10000)veryRare.push([p,min,nLess]);
  if(p<=200||p===997||p===9973||p===99991)ex.push([p,min,Q,rr,nLess]);
  if(min<100*p)narrow.push([p,min,rr,nLess]);
  b.writeUInt32LE(p,0);b.writeBigUInt64LE(BigInt(min),4);b.writeBigUInt64LE(BigInt(Q),12);b.writeUInt32LE(rr[0],20);b.writeUInt32LE(rr[1],24);b.writeUInt32LE(rr[2],28);h.update(b);
  rows++;
}
console.log(JSON.stringify({rows,combos,hist,minRatio,maxRatio,minRatioRow,maxRatioRow,ex,veryRare:veryRare.length,narrow,digest:h.digest("hex"),seconds:(Date.now()-st)/1000},null,2));