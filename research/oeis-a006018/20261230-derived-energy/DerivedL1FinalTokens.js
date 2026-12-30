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
function actual(k){
 const {m,t,q,J,Q,C}=raw(k,8,250000),D=m+3,T=D+1,holes=new Int32Array(Q);
 for(let r=0;r<Q;r++){
  let x=J+r,S=new Set(Array.from({length:2*D+1},(_,j)=>x-D+j));
  for(let a=0;a<q;a++)assert(S.delete(C[a][x]));assert.equal(S.size,1);holes[r]=[...S][0]-x;
 }
 const F=x=>x+holes[mod(x-J,Q)],H=x=>x<J?C[q][x]:x+C[q][J+mod(x-J,Q)]-(J+mod(x-J,Q)),
       V=x=>F(x+T),Vi=x=>F(x)-T,u=lift(V,Vi,2*T,Q),lab=u.lab;
 let M=0,oldEnd=0;
 for(let x=0;x<J;x++){
  let Hx=H(x);
  let S=new Set(Array.from({length:2*D+1},(_,j)=>x-D+j)),valid=true;
  for(let a=0;a<q;a++)if(!S.delete(C[a][x])){valid=false;break;}
  if(!valid||S.size!==1||[...S][0]!==F(x)||![F(x),x-T,x+T].includes(Hx))M=x+1;
 }
 for(let x=0;x<M;x++)for(let i=0;i<=q;i++)oldEnd=Math.max(oldEnd,C[i][x]);
 const start=Math.max(M+4*T,oldEnd+1);
 let p=Array(T).fill(0),Dvec=Array(T).fill(0);
 const add=(v,x)=>{v[lab(x)]++;v[lab(x-T)]--;};
 for(let x=-T;x<0;x++)p[lab(x)]++;
 let checks=0,pre=0,nonzero=0,half=0,deficit=0,lastDef=-1,examples=[],energyCounts={},stable=0;
 // To test before the whole exact model is valid, don’t infer a cut; use start.
 for(let x=0;x<J+Math.min(Q,200);x++){
  let y=H(x);if(y>x){add(Dvec,x);add(Dvec,y);}
  let X=x+1;if(X<start)continue;
  let pred=p.map(z=>1-z),arcs=[],halfNow=0;
  for(let z=X-2*T;z<X;z++)if(V(z)>=X&&H(z)===z+T){
    let a=lab(z),b=lab(z+T);
    if(z+T<X&&H(V(z))===V(z)-T){halfNow++;continue;}
    pred[a]--;pred[b]++;arcs.push([a,b,z]);
  }
  assert.deepEqual(pred,Dvec,{k,X,arcs});
  // Independent unsigned pending profile from all exterior rows.
  let a=Array(T).fill(0),ref=Array.from({length:T},(_,g)=>g<m?4:Math.max(0,D-g)),
      delta=Array(T).fill(0),coords=new Set();
  for(let y=X-T;y<X;y++)for(let i=0;i<=q;i++){
   let f=y<J?C[i][y]:y+C[i][J+mod(y-J,Q)]-(J+mod(y-J,Q));
   if(i<t){assert(Math.abs(f-y)<m);continue;}
   if(f>=X){assert(f-X<T);a[f-X]++;}
  }
  for(let [from,to,z] of arcs){
   let y=z+T,w=y>=X?y:V(z),j=w-X;
   assert(j>=0&&j<T&&!coords.has(j));coords.add(j);delta[j]+=y>=X?1:-1;
  }
  assert.deepEqual(a.map((x,i)=>x-ref[i]),delta);
  let E=delta.reduce((x,y)=>x+Math.abs(y),0);
  assert.equal(E,arcs.length);assert.equal(E%2,0);if(E===0)stable++;
  energyCounts[E]=(energyCounts[E]||0)+1;
  checks++;if(X<J)pre++;if(arcs.length)nonzero++;if(halfNow)half++;
  if(Dvec.some((d,i)=>d<1-p[i])){deficit++;lastDef=X;if(examples.length<3)examples.push({X,arcs,halfNow,D:Dvec.slice()});}
 }
 return {k,J,Q,M,oldEnd,start,checks,pre,nonzero,half,deficit,lastDef,stable,energyCounts,examples};
}
for(let k of [1,2])console.log(JSON.stringify(actual(k)));
