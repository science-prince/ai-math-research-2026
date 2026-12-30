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
function charge(F,H,D,P,X,origin){
 const T=D+1,V=x=>F(x+T),Vi=x=>F(x)-T,u=lift(V,Vi,2*T,P),K=u.reps.length;
 assert.equal(K,T);
 const lab=u.lab,ei=j=>Array.from({length:K},(_,i)=>i===j?1:0);
 const add=(a,j,s)=>{a[j]+=s},wAdd=(a,x,s)=>{add(a,lab(x),s);add(a,lab(x-T),-s);};
 const active=u.reps.map(x=>H(x)===x+T),p=Array(K).fill(0),q=Array(K).fill(0),Wf=Array(K).fill(0),Wh=Array(K).fill(0),Dactual=Array(K).fill(0),predict=Array(K).fill(0),arcs=[];
 for(let x=0;x<P;x++){
  assert.equal(F(F(x)),x);assert.equal(H(H(x)),x);
  assert.notEqual(lab(x),lab(x-T));
  assert(active[lab(x)]=== (H(x)===x+T));
  if(active[lab(x)])assert(!active[lab(x+T)]);
  assert.equal(H(x),active[lab(x)]?x+T:active[lab(x-T)]?x-T:F(x));
 }
 for(let x=-T;x<0;x++)p[lab(x)]++;
 for(let x=X-T;x<X;x++)q[lab(x)]++;
 for(let x=X-T;x<X;x++){
  if(F(x)>=X)wAdd(Wf,F(x),1);
  if(H(x)>=X)wAdd(Wh,H(x),1);
 }
 for(let j=0;j<K;j++){assert.equal(Wf[j],1-q[j]);predict[j]=1-p[j];}
 for(let x=X-2*T;x<X;x++)if(V(x)>=X&&active[lab(x)]){
  let C=lab(x),a=lab(x+T);assert(!active[a]);predict[C]--;predict[a]++;arcs.push([C,a,x]);
 }
 for(let i=0;i<K;i++)assert.equal(predict[i],q[i]-p[i]+Wh[i]);
 if(origin){
  for(let x=0;x<X;x++){let y=origin(x);if(y>x){wAdd(Dactual,x,1);wAdd(Dactual,y,1);}}
  assert.deepEqual(Dactual,predict);
 }
 return {T,K,X,p,q,Wf,Wh,active:active.map(Number),D:predict,arcs};
}
function genuine(k,limit){
 const R=raw(k,8,limit),{m,t,q,J,Q,C}=R,D=m+3;
 const disp=(i,x)=>{let y=J+mod(x-J,Q);return C[i][y]-y;},holes=new Int32Array(Q);
 for(let i=0;i<Q;i++){
  let x=J+i,S=new Set(Array.from({length:2*D+1},(_,j)=>x-D+j));
  for(let a=0;a<q;a++)assert(S.delete(C[a][x]),JSON.stringify({k,a,x,y:C[a][x]}));
  assert.equal(S.size,1);holes[i]=[...S][0]-x;
 }
 const F=x=>x+holes[mod(x-J,Q)],H=x=>x+disp(q,x);
 return {k,J,Q,q,...charge(F,H,D,Q,J,x=>C[q][x])};
}
function synthetic(){
 const N=x=>mod(x,12)===0?x-5:x+7,R=x=>mod(x,12)===7?x+5:x-7;
 const signed7=[-7,-7,-7,7,-7,-7,-7,5,7,7,-7,7,-5,7,7,-7,-7,7,-7,7,-7,-7,7,7,-7,7,-7,7,7,-7,-7,5,-7,7,-7,-7,-5,7,7,7,-7,7,7,7,-7,-7,-7,7,-7,-7,-7,7,7,7,-7,7,7,7,-7,-7,-7,7,-7,-7,-7,7,7,7,-7,7,7,7],H7=x=>x+signed7[mod(x,72)],F=x=>H7(x)===N(x)?R(x):N(x);
 const O=x=>new Set([9,10,14,15,16,19,20,21,25,26,36,41,51,56,66,71]).has(mod(x,72)),H=x=>O(x)?x+8:O(x-8)?x-8:F(x);
 // Repair exactly the four positive endpoints whose periodic mates are negative.
 // This is an artificial Nat involution for testing the origin identity,
 // NOT the original mex origin.
 const pending=Array.from({length:8},(_,x)=>x).filter(x=>H(x)<0);
 assert.deepEqual(pending,[0,2,3,7]);const fix=new Map([[0,2],[2,0],[3,7],[7,3]]);
 const origin=x=>fix.get(x)??H(x);
 for(let x=0;x<144;x++)assert.equal(origin(origin(x)),x);
 return {synthetic:true,pending,results:[8,9,10,15,20,40,72,73,144].map(X=>charge(F,H,7,72,X,origin))};
}
for(let k of [1,2])console.log(JSON.stringify(genuine(k,250000)));
console.log(JSON.stringify(synthetic()));
