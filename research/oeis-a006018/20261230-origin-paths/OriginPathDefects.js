"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto");
const mod=(x,n)=>((x%n)+n)%n;
function raw(k,depth,limit){
 const m=4*k,t=2*m-1,q=t+depth-1,R=q+1,b=x=>x===0?2:x===2?0:x;
 const used=Array.from({length:R},(_,i)=>1n<<BigInt(b(i)));
 const C=Array.from({length:R},(_,i)=>[b(i)]),seen=new Map();
 for(let x=1;x<limit;x++){
  if(x>R+2){
   let key=used.map(w=>w.toString(16)).join(",");
   if(seen.has(key)){let J=seen.get(key),Q=x-J;return {m,t,q,R,J,Q,C};}
   seen.set(key,x);
  }
  let floor=Math.max(0,x-R),row=1n<<BigInt(b(x)-floor);C[0].push(b(x));
  for(let i=1;i<R;i++){
   let z=used[i]|row,v=(z+1n)&~z,y=floor+v.toString(2).length-1;
   used[i]|=v;row|=v;C[i].push(y);
  }
  if(x>=R)for(let i=0;i<R;i++)used[i]>>=1n;
 }
 throw Error("no literal state return");
}
function lift(next,prev,maxgap,per){
 const cyc=new Int32Array(per);cyc.fill(-1);const ht=new Int32Array(per),wind=[];
 for(let r=0;r<per;r++)if(cyc[r]<0){
  let id=wind.length,x=r,j=r;
  do{assert(cyc[j]<0);cyc[j]=id;ht[j]=Math.floor(x/per);let y=next(x);assert(y>x&&prev(y)===x);x=y;j=mod(x,per);}while(j!==r);
  assert((x-r)%per===0);wind.push((x-r)/per);
 }
 const offset=[];let total=0;for(let w of wind){offset.push(total);total+=w;}
 const identifier=x=>{let r=mod(x,per),i=cyc[r];return offset[i]+mod(Math.floor(x/per)-ht[r],wind[i]);};
 const map=new Int32Array(total);map.fill(-1);const reps=[];
 for(let x=-maxgap;x<0;x++)if(next(x)>=0){let id=identifier(x);assert(map[id]===-1);map[id]=reps.length;reps.push(x);}
 assert.equal(reps.length,total);
 const lab=x=>{let i=map[identifier(x)];assert(i>=0);return i;};
 return {lab,reps,wind};
}
function audit(k,depth,limit){
 const {m,t,q,J,Q,C}=raw(k,depth,limit),D=m+(depth-1)/2,p=q-1;
 assert(Number.isInteger(D));
 const disp=(i,x)=>{let y=J+mod(x-J,Q);return C[i][y]-y;};
 const skipped=new Int32Array(Q);
 for(let r=0;r<Q;r++){
  let x=J+r,available=new Set(Array.from({length:2*D-1},(_,j)=>x-D+1+j));
  for(let i=0;i<p;i++)assert(available.delete(C[i][x]),JSON.stringify({k,depth,x,i,y:C[i][x],D}));
  assert.equal(available.size,1);skipped[r]=[...available][0]-x;
 }
 const F=x=>x+skipped[mod(x-J,Q)],O=x=>disp(p,x)===D,G=x=>x+disp(p,x),
       N=x=>O(x)?F(x):x+D,Rv=x=>O(x-D)?F(x):x-D,H=x=>x+disp(q,x);
 for(let x=0;x<Q;x++){
  assert.equal(F(F(x)),x);
  assert(G(x)===F(x)||G(x)===x+D||G(x)===x-D);
  assert.equal(N(Rv(x)),x);assert.equal(Rv(N(x)),x);assert(N(N(x))>x);
  assert(H(x)===N(x)||H(x)===Rv(x));assert.equal(H(H(x)),x);
 }
 const Q2=lift(x=>N(N(x)),x=>Rv(Rv(x)),2*D,Q),M=Q2.reps.length,
       partner=Q2.reps.map(x=>Q2.lab(N(x))),cls=new Int32Array(M),phaseRep=[];
 let paths=0;
 for(let i=0;i<M;i++)if(i<partner[i]){cls[i]=paths+1;cls[partner[i]]=-(paths+1);phaseRep.push(Q2.reps[i]);paths++}
 assert.equal(2*paths,M);
 const lab=x=>Math.abs(cls[Q2.lab(x)])-1,ref=x=>cls[Q2.lab(x)]>0?N(x):Rv(x);
 let e=Array(paths).fill(0),refCross=Array(paths).fill(0),phase=Array(paths).fill(0),ncross=Array(paths).fill(0);
 let crossEdges=0,first=[],last=-1;
 for(let x=0;x<J;x++){
  let y=C[q][x];assert(y!==x);
  if(y>x){
   let a=lab(x),b=lab(y);
   if(a!==b){assert(y<J);e[a]++;e[b]++;crossEdges++;last=Math.max(last,y);if(first.length<8)first.push([x,y,a,b]);}
   else if(y>=J)ncross[a]++;
  }
 }
 for(let x=-D;x<0;x++)if(ref(x)>=0)refCross[lab(x)]++;
 for(let j=0;j<paths;j++){
  let x=phaseRep[j];phase[j]=H(x)===N(x)?0:1;
  assert.equal(phase[j],(e[j]+refCross[j])%2);
 }
 // Independently inspect every actual periodic site against recovered phase.
 for(let x=J;x<J+Q;x++){
  let j=lab(x),selected=phase[j]?ref(x)===N(x)?Rv(x):N(x):ref(x);
  assert.equal(selected,C[q][x]);
 }
 let h=crypto.createHash("sha256");for(let i=0;i<C.length;i++)h.update(C[i].join(",")+";");
 return {k,depth,q,D,J,Q,paths,wind:Q2.wind,e,refCross,phase,crossEdges,last,first,ncross,digest:h.digest("hex")};
}
for(let [k,depth,limit] of [[1,7,50000],[2,7,300000]])console.log(JSON.stringify(audit(k,depth,limit)));
