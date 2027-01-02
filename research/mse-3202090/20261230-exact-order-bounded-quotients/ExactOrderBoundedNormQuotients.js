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
 function test(m,s,J,A){
  const shift=s===1?0:mod(2*m-3);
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
    J[mod((n-2*BB-shift)*iv[q])]=1; A[mod(n*iv[q])]=1;
   }
  }
  return {J,A};
 }
 return {l,test};
}

const cuts=[[1,232413],[2,234219],[3,235501],[4,236495],[5,237307],[6,237994],[7,238589],[8,239114],[9,239583],[10,240008],[11,240395],[12,240752],[13,241082],[14,241389],[15,241677],[16,241947],[24,243665],[32,244902],[48,246663],[64,247922],[96,249705],[128,250975],[192,252770],[256,254046],[384,255847],[512,257125],[768,258929],[1024,260209],[2048,263295],[4096,266382],[8192,269469],[16384,272557],[32768,275645],[65536,278733]];

const mods=smallPrimes.map(prep);
const digest=createHash("sha256");
function v(n,l){let k=0;while(n%l===0){n/=l;k++;}return k;}
function allowedA(a){return a%3!==0 && v(a,2)%3===0 && (a&(a-1))!==0;}
function mod(x,l){return ((x%l)+l)%l;}
function trim(z,mask,l) {
 if(!z.r.length)return;
 if(z.step>z.cap){z.r=z.r.filter(r=>mask[r%l]);return;}
 let inv=1;while((z.step*inv)%l!==1)inv++;
 const newStep=z.step*l,p=[];
 for(let j=0;j<l;j++)if(mask[j])p.push(j);
 const newR=[];
 for(const r of z.r)for(const j of p){
  const k=mod((j-r)*inv,l);
  const v=r+z.step*k;
  if(v<=z.cap&&(v>0||newStep<=z.cap) && (newStep<=z.cap||!z.A||allowedA(v)))newR.push(v);
 }
 z.step=newStep;z.r=newR;
}
function express(z){
 if(!z.r.length||z.step>z.cap)return z.r.sort((a,b)=>a-b);
 const L=[];
 for(let a of z.r){if(a===0)a=z.step;for(;a<=z.cap;a+=z.step)if(!z.A||allowedA(a))L.push(a);}
 return L.sort((a,b)=>a-b);
}
let count=0,open=0,classes=[0,0];
for(let t=1;t<cuts.length;t++){
 const jcap=cuts[t][0],aCap=Math.floor(29*(jcap+1)/10),lo=cuts[t-1][1]+1,hi=cuts[t][1],bands=[0,0],passes=[];
 for(let m=lo;m<=hi;m++){
  if(m%6!==2&&m%6!==4)continue;
  count++;
  const out=[];
  for(const s of [1,-1]){
   const J={step:1,r:[0],cap:jcap,A:false},A={step:1,r:s===-1?[0]:[],cap:aCap,A:true};
   for(const {l,test} of mods){
    if(!J.r.length&&!A.r.length)break;
    const ans=test(m,s,new Uint8Array(l),new Uint8Array(l));
    trim(J,ans.J,l);trim(A,ans.A,l);
   }
   const j=express(J),a=express(A);
   out.push([j,a]);
   if(j.length||a.length)passes.push([m,s,j,a]);
  }
  digest.update(JSON.stringify([m,out])+"\n");
  if(out.some(r=>r.some(q=>q.length)))open++;
  else {bands[(m%6-2)/2]++;classes[(m%6-2)/2]++;}
 }
 console.log(JSON.stringify({jcap,lo,hi,aCap,ruled:bands,remaining:passes.length,examples:passes.slice(0,6)}));
}
console.log(JSON.stringify({count,open,classes,sha:digest.digest("hex")}));
assert.equal(open,0);
