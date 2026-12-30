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
 function test(m,s,j){
  const shift=s===1?0:mod(2*m-3);
  for(const {q,tr,norm,mul,adj,pow,invpowers} of set){
   let r=1,a=q,e=m;
   while(e){if(e%2)r=(r*a)%l;e=Math.floor(e/2);a=a*a%l;}
   const pchoices=vals[mod(r-q)];
   if(!pchoices.length)continue;
   const ai=pow(invpowers[s===1?1:0],m);
   for(const p of pchoices){
    const ep=mul([p,mod(-1),0],ai),ei=adj(ep);
    const [u,v]=s===1?[ei,ep]:[ep,ei]; // eta, eta^-1
    const n=mod(norm([mod(u[0]-s),u[1],u[2]])*iv[q]);
    const BB=mod((1+u[0]+s*v[0]-s*tr(v)+u[2]+s*v[2])*iv[q]);
    if(!mod(n-2*BB-shift-q*j))return true;
   }
  }
  return false;
 }
 return {l,test};
}
const mods=smallPrimes.map(prep);
const lo=229326,hi=232413,rows=[];
const bysign=new Map(),bypr=new Map(),remain=[];
for(let m=lo;m<=hi;m++){
 if(m%6!==2&&m%6!==4)continue;
 const srow=[];
 for(const s of [1,-1]){
  let v=0;
  for(const {l,test} of mods) if(!test(m,s,1)){v=l;break;}
  srow.push(v);
  const key=s+":"+v;
  bysign.set(key,(bysign.get(key)||0)+1);
 }
 rows.push([m,...srow]);
 if(srow.every(x=>x)){const k=srow.join(":"); bypr.set(k,(bypr.get(k)||0)+1);}
 else remain.push([m,...srow]);
}
const r=[rows.filter(x=>x[0]%6===2&&x[1]&&x[2]).length,rows.filter(x=>x[0]%6===4&&x[1]&&x[2]).length];
console.log(JSON.stringify({lo,hi,rows:rows.length,ruled:r,remaining:remain.length,contres:remain.slice(0,16),by:[...bysign],pairs:[...bypr],hash:createHash("sha256").update(JSON.stringify(rows)).digest("hex")}));
