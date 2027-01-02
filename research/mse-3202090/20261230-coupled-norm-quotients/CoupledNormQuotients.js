"use strict";
const {createHash}=require("node:crypto");
const assert=require("node:assert/strict");
const smallPrimes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197];
function prep(l){
 const mod=n=>((n%l)+l)%l;
 const iv=[0];
 for(let i=1;i<l;i++)for(let j=1;j<l;j++)if(i*j%l===1){iv[i]=j;break;}
 const vals=Array.from({length:l},()=>[]);
 for(let p=1;p<l;p++) vals[mod(p*p*p-p)].push(p);
 const set=[];
 for(let q=1;q<l;q++){
  if((l===2||l===3)&&q!==1)continue;
  const tr=v=>mod(3*v[0]+2*v[2]);
  const norm=([a,b,c])=>mod(a*a*a+2*a*a*c-a*b*b+a*c*c-b*b*b*q+b*(3*a*c*q+c*c*q)+c*c*c*q*q);
  const mul=([a,b,c],[d,e,f])=>{
   const v=b*f+c*e,w=c*f;
   return [mod(a*d-q*v),mod(a*e+b*d+v-q*w),mod(a*f+b*e+c*d+w)];
  };
  const adj=([a,b,c])=>{
   const v=[a,b,c],T=tr(v),Z=mul(v,v);
   const S=mod(3*a*a+4*a*c+c*c-b*b+3*q*b*c);
   return [mod(Z[0]-T*a+S),mod(Z[1]-T*b),mod(Z[2]-T*c)];
  };
  const pow=(x,n)=>{let y=[1,0,0];while(n){if(n%2)y=mul(y,x);n=Math.floor(n/2);x=mul(x,x);}return y;};
  const ip=s=>adj([mod(-s),1,0]).map(a=>mod(a*iv[mod(-q)]));
  const invpowers=[ip(-1),ip(1)];
  set.push({q,tr,norm,mul,adj,pow,invpowers});
 }
 function test(m,s){
  const x=2*m-3,shift=s===1?0:mod(x);
  const pairs=[],seen=new Uint8Array(l*l);
  for(const {q,tr,norm,mul,adj,pow,invpowers} of set){
   let r=1,a=q,e=m;
   while(e){if(e%2)r=(r*a)%l;e=Math.floor(e/2);a=a*a%l;}
   const pchoices=vals[mod(r-q)].filter(p=>(m-1)%l!==0||p===1);
   if(!pchoices.length)continue;
   const ai=pow(invpowers[s===1?1:0],m);
   for(const p of pchoices){
    const ep=mul([p,mod(-1),0],ai),ei=adj(ep);
    const [u,v]=s===1?[ei,ep]:[ep,ei]; // eta, eta^-1
    const n=mod(norm([mod(u[0]-s),u[1],u[2]])*iv[q]);
    const BB=mod((1+u[0]+s*v[0]-s*tr(v)+u[2]+s*v[2])*iv[q]);
    const jj=mod((n-2*BB-shift)*iv[q]),CC=mod((u[1]+s*v[1])*iv[q]),S=tr(v);
    if(l===2){
     for(let kk=0;kk<l;kk++)if(!seen[jj*l+kk]){seen[jj*l+kk]=1;pairs.push([jj,kk]);}
    }else{
     const kk=mod((s===1?-S+3-CC-jj+mod((x*x-q)*iv[4%l]):S+4-CC-jj-m)*iv[q]);
     if(!seen[jj*l+kk]){seen[jj*l+kk]=1;pairs.push([jj,kk]);}
    }
   }
  }
  return pairs;
 }
 return {l,test};
}


const cuts=[[65536,278733],[131072,281821],[262144,284908],[524288,287996],[1048576,291084],[2097152,294172],[4194304,297260],[8388608,300348]];
const mods=smallPrimes.map(prep);
const digest=createHash("sha256");
const Q=88448270253;
const ceil=(p,q)=>Number((BigInt(p)+BigInt(q)-1n)/BigInt(q));
function kcap(m,J){
 let r=Math.ceil(Math.sqrt(116*(J+1)/5));
 assert(5*r*r>=116*(J+1));
 return r+ceil(58*(J+1),50*4455)+ceil(J+m*m+m+5,Q)+1;
}
function mod(a,l){return ((a%l)+l)%l;}
function trim(D,L,P,l,J,K){
 if(!L.length||!P.length)return [];
 if(D>J){
  const a=new Uint8Array(l*l);
  for(const [j,k] of P)a[j*l+k]=1;
  const out=[];
  for(let i=0;i<L.length;i+=2){
   const j=L[i],k=L[i+1];
   if(a[(j%l)*l+mod(k,l)])out.push(j,k);
  }
  return out;
 }
 let iv=1;
 while(D*iv%l!==1)iv++;
 const E=D*l,out=[];
 if(D>2*K){
  const bins=Array.from({length:l},()=>[]);
  for(const [j,k] of P)bins[k].push(j);
  for(let t=0;t<L.length;t+=2){
   const a=L[t],b=L[t+1],bin=bins[mod(b,l)];
   for(const j of bin){
    const jj=a+D*mod((j-a)*iv,l);
    if(jj<=J&&(jj>0||E<=J))out.push(jj,b);
   }
  }
 }else{
  for(let t=0;t<L.length;t+=2){
   const a=L[t],b=L[t+1];
   for(const [j,k] of P){
    const kk=b+D*mod((k-b)*iv,l);
    if(kk>K && E-kk>K)continue;
    const jj=a+D*mod((j-a)*iv,l);
    if(jj>J||(!jj&&E>J))continue;
    out.push(jj,E>2*K&&kk>K?kk-E:kk);
   }
  }
 }
 return out;
}
function final(D,L,J,K){
 const o=[];
 if(D>J){for(let i=0;i<L.length;i+=2)o.push([L[i],L[i+1]]);}
 else for(let i=0;i<L.length;i+=2){
  for(let a=L[i]||D;a<=J;a+=D){
   if(D>2*K)o.push([a,L[i+1]]);
   else for(let b=L[i+1]-D*Math.floor((K+L[i+1])/D);b<=K;b+=D)o.push([a,b]);
  }
 }
 return o.sort((x,y)=>x[0]-y[0]||x[1]-y[1]);
}
const lim=cuts.length;
let total=0,pending=0,peak=0;
for(let i=1;i<lim&&i<cuts.length;i++){
 const J=cuts[i][0],lo=cuts[i-1][1]+1,hi=cuts[i][1],K=kcap(hi,J);
 assert(J>2*K);
 const remain=[],counts=[0,0];
 let wall=Date.now();
 for(let m=lo;m<=hi;m++){
  if(m%6!==2&&m%6!==4)continue;
  const rows=[];
  for(const s of [1,-1]){
   let D=1,L=[0,0];
   for(const {l,test} of mods){
    if(!L.length)break;
    const P=test(m,s);
    L=trim(D,L,P,l,J,K);
    if(D<=J)D*=l;
    peak=Math.max(peak,L.length/2);
   }
   rows.push(final(D,L,J,K));
  }
  if(rows.some(r=>r.length))remain.push([m,rows]);
  else counts[(m%6-2)/2]++;
  total++;digest.update(JSON.stringify([m,rows])+"\n");
 }
 pending+=remain.length;
 console.log(JSON.stringify({J,K,lo,hi,counts,remaining:remain.length,examples:remain.slice(0,8),peak,elapsedMs:Date.now()-wall}));
}
console.log(JSON.stringify({total,pending,sha:digest.digest("hex")}));

assert.equal(pending,0);
