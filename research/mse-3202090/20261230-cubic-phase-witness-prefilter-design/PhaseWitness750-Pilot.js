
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
function direct(q,mode,dt){
 let es=[2,4],D=6,cost=0,calls=0,max=6;
 for(let j=0;j<P.length;j++){
  const ms=groups[j];let R=P[j];
  if(mode){
   R=D;for(const l of ms){const d=dt.get(l)[0];R=R/gcd(R,d)*d;}
  }
  const n=R/D,next=[];assert.equal(n%1,0);
  for(const e of es)for(let k=0;k<n;k++){
   cost++;const r=e+k*D;
   if(ms.every(l=>{calls++;const [d,b]=dt.get(l);return b[r%d];}))next.push(r);
  }
  es=next;D=R;max=Math.max(max,D);
  if(es.length===0)break;
 }
 return [!!es.length,cost,calls,max];
}
const initial6=new Uint8Array([0,0,1,0,1,0]);
function projection(dt,budget=50000){
 let A=[[6,initial6,2]],cost=0,max=6,steps=0;
 for(const [d,v,n] of dt.values()) {
  if(!n)return [false,cost,max,steps];
  if(n!==d)A.push([d,v,n]);
 }
 while(A.length){
  const ps=new Set(A.flatMap(([d])=>factors(d)));
  let p=0,L=Infinity;
  for(const k of ps){
   let M=1;for(const [d] of A)if(d%k===0)M=M/gcd(M,d)*d;
   if(M<L){p=k;L=M;}
  }
  assert.ok(p>0);
  if(L>budget)return [null,cost,max,steps];
  const group=A.filter(([d])=>d%p===0);A=A.filter(([d])=>d%p!==0);
  let reduct=L;while(reduct%p===0)reduct/=p;
  group.sort((a,b)=>a[2]*b[0]-b[2]*a[0]);
  const [d,seed]=group.shift(),out=new Uint8Array(reduct);let n=0;
  max=Math.max(max,L);steps++;
  main:for(let a=0;a<d;a++)if(seed[a])for(let r=a;r<L;r+=d){
   const j=r%reduct;if(out[j])continue;
   cost++;
   if(group.every(([d,v])=>v[r%d])){out[j]=1;if(++n===reduct)break main;}
  }
  if(!n)return [false,cost,max,steps];if(n!==reduct)A.push([reduct,out,n]);
 }
 return [true,cost,max,steps];
}

function quick(orderMap,D,e){
 for(const [d,a] of orderMap.values()){
   const g=gcd(D,d),r=e%g;let ok=false;
   for(let m=r;m<d;m+=g)if(a[m]){ok=true;break;}
   if(!ok)return false;
 }
 return true;
}

function bestBlock(tab,e,limit){
 let best=null;
 for(const [l,[d,a]] of tab)if(d/gcd(120,d)<=limit){
   const g=gcd(120,d),r=e%g;let ok=false;
   for(let m=r;m<d;m+=g)if(a[m]){ok=true;break;}
   if(!ok){const cand=[d/g,l,d,r];if(!best||cand[0]<best[0])best=cand;}
 }
 return best;
}
function pre(q0,w){
 const ps=primeList(Math.floor(Math.sqrt(q0+24*(w-1))));
 const limits=[1,2,3,4,6,12,5000];
 let prime=0,pre=0,n=0,results=limits.map(x=>[x,0,0,0]),used=new Map();
 for(let j=0;j<w;j++){
   const q=q0+24*j;
   if(ps.some(p=>p*p<=q&&q%p===0))continue;
   prime++;if(pref.some(l=>q%l===l-1))continue;pre++;
   const [tab]=orders(q);
   let a=[2,4],D=6;
   for(let i=0;i<=3;i++){
     const R=P[i],z=[];
     for(const e of a)for(let m=e;m<R;m+=D){
       if(groups[i].every(l=>{const [d,b]=tab.get(l);return b[m%d]}))z.push(m);
     }
     a=z;D=R;
   }
   n+=a.length;
   for(const st of results){
     let rem=0;
     for(const e of a){
       const w=bestBlock(tab,e,st[0]);
       if(w===null)rem++;
       else{
        st[3]+=w[0];
        if(st[0]===5000)used.set(w[1],1+(used.get(w[1])||0));
       }
     }
     st[1]+=rem;if(rem)st[2]++;
   }
 }
 console.log(JSON.stringify({q0,slots:w,prime,pre,prefPairs:n,limitPairsBasesAndWitnessChecks:results,
 usedTop:[...used].sort((a,b)=>b[1]-a[1]).slice(0,10)}));
}
pre(25,1024);pre(421850425,1024);
