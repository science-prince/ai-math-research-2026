"use strict";

const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
function matches(L,R){
 const D=L.map(x=>R.map(y=>!y.some(v=>x.includes(v))));
 const ok=perms.find(p=>p.every((z,j)=>D[j][z]));
 return {D,ok};
}
function candidates(G){
 const r=[];
 for(let i=0;i<3;i++){
  const P=G[i],O=G.filter((_,j)=>i!==j);
  for(let k=1;k<P.length-2;k++){
   const u=P[k],v=P[k+1],a=O.findIndex(x=>x.includes(u)),b=O.findIndex(x=>x.includes(v));
   if(a<0||b<0||a===b)continue;
   const Q=O[a],R=O[b],s=Q.indexOf(u),t=R.indexOf(v);
   const L=[P.slice(0,k+1).reverse(),Q.slice(0,s+1).reverse(),Q.slice(s)];
   const Rr=[P.slice(k+1),R.slice(0,t+1).reverse(),R.slice(t)];
   r.push({i,k,u,v,arms:L.concat(Rr),D:matches(L,Rr).D,ok:matches(L,Rr).ok});
  }
 }
 return r;
}
function canon(a){return a.slice(0,3).sort((p,q)=>p.at(-1)-q.at(-1)).concat(a.slice(3).sort((p,q)=>p.at(-1)-q.at(-1)));}
function search(c,max=4000){
 const start=canon(c.arms);
 const key=a=>a.map(x=>x.join(",")).join(";");
 const seen=new Set([key(start)]);
 const stack=[[start,[]]];
 for(let ind=0;ind<stack.length&&ind<max;ind++){
  const [arms,log]=stack[ind];
  const r=matches(arms.slice(0,3),arms.slice(3));
  if(r.ok)return {arms,r,log,states:ind+1};
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
   const A=arms[i],B=arms[j];
   for(let x=1;x<A.length-1;x++){
    const v=A[x];const y=B.indexOf(v);
    if(y<=0||y>=B.length-1)continue;
    const C=A.slice(0,x+1).concat(B.slice(y+1)),D=B.slice(0,y+1).concat(A.slice(x+1));
    if(new Set(C).size!==C.length||new Set(D).size!==D.length)continue;
    const all=arms.slice();
    all[i]=C;all[j]=D;
    const a=canon(all),p=key(a);
    if(seen.has(p))continue;
    seen.add(p);
    stack.push([a,log.concat([[A.at(-1),B.at(-1),v]])]);
   }
  }
 }
 return {exhausted:stack.length<=max,count:stack.length};
}

function one(a0){
 const r=matches(a0.slice(0,3),a0.slice(3));
 if(r.ok)return {zero:true};
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
  let A=a0[i],B=a0[j];
  for(let p=1;p<A.length-1;p++){
   let y=B.indexOf(A[p]);
   if(y<=0||y>=B.length-1)continue;
   let C=A.slice(0,p+1).concat(B.slice(y+1)),D=B.slice(0,y+1).concat(A.slice(p+1));
   if(new Set(C).size!==C.length||new Set(D).size!==D.length)continue;
   let a=a0.slice();a[i]=C;a[j]=D;
   if(matches(a.slice(0,3),a.slice(3)).ok)return {zero:false,arm:[A.at(-1),B.at(-1),A[p]]};
  }
 }
 return null;
}
let seed=20261231;
function shuf(A){let a=A.slice();for(let i=a.length-1;i>0;i--){seed=Math.imul(seed,1664525)+1013904223|0;const j=(seed>>>0)%(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
{const samples=[];
for(const s of [2,3,4,6]){
 const X=[...Array(s)].map((_,i)=>i),Y=X.map(x=>x+s),Z=Y.map(x=>x+s);
 let natural=0,repaired=0,neither=0,fail=null,first=null;
 for(let r=0;r<2000;r++){
  let G=[shuf(X.concat(Z)),shuf(X.concat(Y)),shuf(Y.concat(Z))].map((a,i)=>[3*s+2*i,...a,3*s+2*i+1]);
  const cc=candidates(G);
  if(cc.some(c=>c.ok)){natural++;continue;}
  const h=cc.find(c=>one(c.arms));
  if(h){repaired++;if(!first)first=G;}else{neither++;if(!fail)fail=G;}
 }
 samples.push({s,natural,repaired,neither,fail,first});
}
console.log(JSON.stringify(samples.map(({s,natural,repaired,neither})=>[s,natural,repaired,neither])));}
{seed=20261231;const samples=[];
for(const s of [8,10,12,16,20]){
 const X=[...Array(s)].map((_,i)=>i),Y=X.map(x=>x+s),Z=Y.map(x=>x+s);
 let natural=0,repaired=0,neither=0,fail=null,first=null;
 for(let r=0;r<1000;r++){
  let G=[shuf(X.concat(Z)),shuf(X.concat(Y)),shuf(Y.concat(Z))].map((a,i)=>[3*s+2*i,...a,3*s+2*i+1]);
  const cc=candidates(G);
  if(cc.some(c=>c.ok)){natural++;continue;}
  const h=cc.find(c=>one(c.arms));
  if(h){repaired++;if(!first)first=G;}else{neither++;if(!fail)fail=G;}
 }
 samples.push({s,natural,repaired,neither,fail,first});
}
console.log(JSON.stringify(samples.map(({s,natural,repaired,neither})=>[s,natural,repaired,neither])));}

const G=[
 [18,2,0,1,16,15,13,3,5,12,4,14,17,19],
 [20,3,0,8,2,4,1,5,7,10,6,9,11,21],
 [22,7,6,15,17,8,9,13,14,12,16,10,11,23]
];
const cs=candidates(G);
if(cs.length!==12||cs.some(c=>one(c.arms)))throw Error("adversarial boundary");
const g=cs.find(x=>x.i===0&&x.u===1&&x.v===16);
const rec=search(g,4000);
if(!rec.r.ok||rec.log.length!==2||JSON.stringify(rec.log)!=="[[21,19,5],[19,20,4]]")throw Error("expected two-step repair");
console.log("adversarial core",cs.length,"natural and any one swap all fail; two-swap repair",JSON.stringify(rec.log),JSON.stringify(rec.r.D));
