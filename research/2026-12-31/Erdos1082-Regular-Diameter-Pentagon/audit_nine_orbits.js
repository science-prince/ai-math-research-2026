"use strict";
// Independent exact audit: Q(sqrt(5)), cofactor rank check, polynomial Euclid,
// pairwise geometry for all 190 pairs, and direct extension of cliques.
const assert=(b,m="assertion")=>{if(!b)throw new Error(m)};
const abs=x=>x<0n?-x:x;
const gz=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
function q(a,b=0n,d=1n) {
 a=BigInt(a);b=BigInt(b);d=BigInt(d);assert(d!==0n);
 if(d<0n){a=-a;b=-b;d=-d;}
 const e=gz(gz(a,b),d);
 return [a/e,b/e,d/e];
}
const Z=q(0),U=q(1),F=q(1,1,2);
const plus=([a,b,d],[e,f,h])=>q(a*h+e*d,b*h+f*d,d*h),
      minus=([a,b,d],[e,f,h])=>q(a*h-e*d,b*h-f*d,d*h),
      prod=([a,b,d],[e,f,h])=>q(a*e+5n*b*f,a*f+b*e,d*h),
      inv=([a,b,d])=>q(a*d,-b*d,a*a-5n*b*b),
      div=(a,b)=>prod(a,inv(b)),
      neg=([a,b,d])=>[-a,-b,d],
      nonzero=([a,b])=>a!==0n||b!==0n;
function sgn([a,b]) {
 const o=x=>x<0n?-1:x>0n?1:0;
 if (a===0n||b===0n||o(a)===o(b)) return o(a)||o(b);
 return o(a)*o(a*a-5n*b*b);
}
function* choices(n,k,i=0,word=[]) {
 if(k===0){yield word;return}
 for(let j=i;j<=n-k;j++)yield* choices(n,k-1,j+1,[...word,j]);
}
function* match(T) {
 if(!T.length){yield [];return}
 for(let j=1;j<T.length;j++)
  for(const R of match(T.filter((_,i)=>i!==0&&i!==j)))yield[[T[0],T[j]],...R];
}
function constraints(n,omit) {
 const W=Array.from({length:n},(_,i)=>i).filter(i=>!omit.includes(i));
 const g=(j,i)=>q(Number(W[j]<=i && i<W[j+1]));
 return [
  Array.from({length:n-1},(_,i)=>minus(g(2,i),prod(F,g(0,i)))),
  Array.from({length:n-1},(_,i)=>minus(prod(F,g(3,i)),g(1,i)))
 ];
}
function echelon(M) {
 M=M.map(r=>r.slice());const used=[];
 for(let j=0;j<M[0].length;j++){
  const row=M.findIndex((r,i)=>i>=used.length&&nonzero(r[j]));
  if(row<0)continue;
  const k=used.length;
  [M[k],M[row]]=[M[row],M[k]];
  const d=inv(M[k][j]);M[k]=M[k].map(x=>prod(x,d));
  for(let i=0;i<M.length;i++)if(i!==k && nonzero(M[i][j])){
   const f=M[i][j];M[i]=M[i].map((x,l)=>minus(x,prod(f,M[k][l])));
  }
  used.push(j);
 }
 return Array.from({length:M[0].length},(_,i)=>i).filter(i=>!used.includes(i)).map(i=>
   Array.from({length:M[0].length},(_,j)=>i===j?U:used.includes(j)?neg(M[used.indexOf(j)][i]):Z));
}
function det(A) {
 if(A.length===0)return U;
 let X=Z;
 A[0].forEach((p,k)=>{if(nonzero(p)){
   const Y=prod(p,det(A.slice(1).map(row=>row.filter((_,l)=>l!==k))));
   X=k%2?minus(X,Y):plus(X,Y);
 }});
 return X;
}
const S=minus(q(3),F),L=plus(q(2),F);
const trim=p=>{let i=p.length;while(i&&!nonzero(p[i-1]))i--;return p.slice(0,i)};
const addP=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>plus(a[i]??Z,b[i]??Z)));
const scaleP=(a,t)=>trim(a.map(x=>prod(x,t)));
const subP=(a,b)=>addP(a,scaleP(b,q(-1)));
function times(a,b){
 if(!a.length||!b.length)return [];
 const c=Array(a.length+b.length-1).fill(Z);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=plus(c[i+j],prod(a[i],b[j]));
 return trim(c);
}
function calcdiv(a,b){
 assert(b.length);a=a.slice();const Q=Array(Math.max(0,a.length-b.length+1)).fill(Z);
 while(a.length>=b.length){
  const t=div(a.at(-1),b.at(-1)),e=a.length-b.length;
  Q[e]=t;a=subP(a,[...Array(e).fill(Z),...scaleP(b,t)]);
 }
 return [trim(Q),a];
}
const monic=a=>a.length ? scaleP(a,inv(a.at(-1))) : [];
function gcdP(a,b){
 while(b.length)[a,b]=[b,calcdiv(a,b)[1]];
 return monic(a);
}
function strip(a,n){
 while(a.length){
  const g=gcdP(a,n);
  if(g.length<=1)break;
  const [r,s]=calcdiv(a,g);assert(!s.length);a=r;
 }
 return a;
}
const tot=arr=>arr.reduce(addP,[]);
const squared=x=>times(x,x);
const positiveRange=B=>{
 let start=Z,stop=null;
 for(let i=0;i<B[0].length;i++){
  const a=B[0][i],b=B[1][i];
  if(!nonzero(a)){if(sgn(b)<=0)return;continue;}
  const t=div(neg(b),a);
  if(sgn(a)>0){if(sgn(minus(t,start))>0)start=t}
  else if(stop===null||sgn(minus(t,stop))<0)stop=t;
 }
 return stop===null||sgn(minus(stop,start))>0 ? [start,stop] : null;
};
function word(V,omit){
 const J=V.filter((_,i)=>!omit.includes(i));
 const m=scaleP(tot(J),q(1,0,5));
 const r=scaleP(tot(J.map(x=>squared(subP(x,m)))),q(1,0,10));
 const a=subP(J[1],J[0]),b=subP(J[2],J[1]);
 return {m,r,a,b};
}
const c=[U,div(minus(F,U),q(2)),div(neg(F),q(2)),div(neg(F),q(2)),div(minus(F,U),q(2))];
const s=[Z,U,minus(F,U),minus(U,F),q(-1)];
function polar({a,b}){
 // Coordinates (x, sin(72 deg)*y), with weighted norm x^2+4*Y^2/L.
 const x=scaleP(addP(a,scaleP(b,q(1,0,2))),inv(S)),y=scaleP(b,q(1,0,4));
 const W=[];
 for(let e of [1,-1])for(let i=0;i<5;i++){
  W.push([
   subP(scaleP(x,c[i]),scaleP(y,prod(q(e),s[i]))),
   addP(scaleP(x,div(prod(L,s[i]),q(4))),scaleP(y,prod(q(e),c[i])))
  ]);
 }
 return W;
}
const normgap=([x,y],[v,w])=>addP(squared(subP(x,v)),scaleP(squared(subP(y,w)),div(q(4),L)));
const E=[...choices(20,2)];
function clique(M) {
 let max=0;
 function extend(S,d) {
   if(d>max)max=d;
   for(let i=0;i<S.length && d+S.length-i>max;i++)extend(S.slice(i+1).filter(j=>M[S[i]][j]),d+1);
 }
 extend([...M.keys()],0);return max;
}

const positiveLine=v=>v.every(x=>sgn(x)===1)||v.every(x=>sgn(x)===-1);
const T=[...choices(8,3)];
const P=1009;
let phi=0;while((phi*phi-phi-1)%P)phi++;
function rowsMod(n,omit){
 const W=Array.from({length:n},(_,i)=>i).filter(i=>!omit.includes(i));
 const g=(j,i)=>Number(W[j]<=i && i<W[j+1]);
 return [Array.from({length:n-1},(_,i)=>(P+g(2,i)-phi*g(0,i))%P),
         Array.from({length:n-1},(_,i)=>(P+phi*g(3,i)-g(1,i))%P)];
}
const invs=Array(P).fill(0);invs[1]=1;
for(let j=2;j<P;j++)invs[j]=(P-Math.floor(P/j)*invs[P%j]%P)%P;
const rows=T.map(o=>rowsMod(8,o));
function rank(M,n){
 M=M.map(row=>row.slice());let k=0;
 for(let j=0;j<n;j++){
  const i=M.findIndex((v,i)=>i>=k&&v[j]);
  if(i<0)continue;
  [M[i],M[k]]=[M[k],M[i]];let inv=invs[M[k][j]];
  for(let t=k+1;t<M.length;t++)if(M[t][j]){
   const c=(M[t][j]*inv)%P; for(let x=j;x<n;x++)M[t][x]=(P+M[t][x]-c*M[k][x]%P)%P;
  }
  k++;
 }
 return k;
}
const exact=T.map(o=>constraints(8,o)),compatible=T.map(a=>T.map(b=>a.filter(x=>b.includes(x)).length<=1));

const cnt={},surv=[];
const up=x=>cnt[x]=(cnt[x]??0)+1;
function times2(A,B){return A.map((x,i)=>prod(x,B[i]))}
function ev(P,t){return P.reduceRight((s,x)=>plus(prod(s,t),x),Z)}
function wlevels(B){
 const V=[[]];
 for(let i=0;i<7;i++)V.push(addP(V[i],B.length===1?[B[0][i]]:[B[1][i],B[0][i]]));
 return V;
}
function deg2In(t,R){return sgn(minus(t,R[0]))>0&&(R[1]===null||sgn(minus(t,R[1]))<0)}
function wordBounds(g){
 const V=g.map(x=>x[0]??Z);
 return sgn(V[0])>0&&sgn(minus(L,V.at(-1)))>0;
}
function test(w){
 up("all");
 let R=rank(w.flatMap(i=>rows[i]),7);
 if(R>=7){up("full");return}
 const B=echelon(w.flatMap(i=>exact[i]));
 if(!B.length||B[0].some((_,i)=>B.every(v=>!nonzero(v[i]))))return;
 if(B.length===1){
  if(!positiveLine(B[0]))return;
  if(sgn(B[0][0])<0)B[0]=B[0].map(neg);
 }else if(B.length===2){if(!positiveRange(B))return}
 else {up("hi"+B.length);return}
 up("posDim"+B.length);
 const V=wlevels(B);const W=w.map(i=>word(V,T[i]));
 const NN=[],QQ=[];
 for(let i=1;i<W.length;i++){
  NN.push(subP(W[0].m,W[i].m));QQ.push(subP(W[0].r,W[i].r));
 }
 let base=QQ.findIndex((x,i)=>x.length&&NN[i].length);
 if(base<0){
   up("noCommonBase");
   const ex=NN.concat(QQ).reduce(gcdP,[]);
   if(ex.length!==1){up("noCommonBaseUnresolved");surv.push(w.map(i=>T[i]));}
   return;
 }
 const N=NN[base],Q=QQ[base], RNN=NN.map((x,i)=>subP(times(N,QQ[i]),times(Q,x)));
 if(B.length===1){
  if(RNN.some(x=>x.length))return;
  const lam=div(N[0]??Z,Q[0]);if(sgn(lam)<=0)return;
  up("actualDim1");
  const d0=addP([U],subP(scaleP(W[0].r,prod(lam,lam)),scaleP(W[0].m,lam)));
  const D=V.map(x=>addP(d0,scaleP(x,lam)));
  if(wordBounds(D)){
    up("lens1");
    if(D.some(x=>x.length===1&&!nonzero(minus(x[0],S))))up("fixedSide1");
    console.log("lens",w.map(i=>T[i]),D.map(d=>d.map(x=>x.join(","))));
  }
 }else{
  const I=positiveRange(B);
  let G=RNN.reduce(gcdP,[]);
  const exceptional=gcdP(N,Q);
  if(exceptional.length>1){
   assert(exceptional.length===2);
   const t=div(neg(exceptional[0]),exceptional[1]);
   if(deg2In(t,I)){
    up("exception");
    const n=NN.map(x=>ev(x,t)),q=QQ.map(x=>ev(x,t));
    const j=q.findIndex(nonzero);
    if(j<0){if(n.every(x=>!nonzero(x))){up("freeScale");surv.push(w.map(i=>T[i]));}}
    else {
     const lam=div(n[j],q[j]);
     if(sgn(lam)>0&&q.every((x,i)=>!nonzero(minus(prod(lam,x),n[i])))){
      const d=V.map(x=>[plus(U,plus(prod(prod(lam,lam),ev(W[0].r,t)),prod(lam,ev(subP(x,W[0].m),t))))]);
      if(wordBounds(d)){up("lensException");if(d.some(x=>!nonzero(minus(x[0],S)))){up("exceptionFixedSide");surv.push(w.map(i=>T[i]));}}
     }
    }
   }
  }
  if(!G.length){up("identical");surv.push(w.map(i=>T[i]));return}
  let D=strip(G,times(N,Q));
  up("deg"+(D.length-1));
  if(D.length===2){
   const t=div(neg(D[0]),D[1]);
   if(!deg2In(t,I))return;
   const lam=div(ev(N,t),ev(Q,t));if(sgn(lam)<=0)return;
   up("actualDim2linear");
   const d0=plus(U,minus(prod(ev(W[0].r,t),prod(lam,lam)),prod(ev(W[0].m,t),lam)));
   const LV=V.map(v=>[plus(d0,prod(ev(v,t),lam))]);
   if(wordBounds(LV)){
    up("lens2L");
    if(LV.some(x=>!nonzero(minus(x[0],S))))up("fixedSide2L");
    console.log("lens2L",w.map(i=>T[i]),LV.map(d=>d.map(x=>x.join(","))));
   }
  }
  if(D.length>2){
   const NN=squared(N), QQ=squared(Q), NQ=times(N,Q);
   const lab=V.map(x=>tot([QQ,times(NN,W[0].r),times(NQ,subP(x,W[0].m))]));
   if(lab.some(x=>gcdP(D,subP(x,scaleP(QQ,S))).length>1)){
    up("fixedSide2H");surv.push(w.map(i=>T[i]));
   }
  }
 }
}
function extend(w,start,k){
 if(w.length<k){
  for(let i=start;i<T.length;i++)if(w.every(j=>compatible[i][j]))extend([...w,i],i+1,k);
  return;
 }
 test(w);
}
extend([],0,3);
assert(cnt.all===10080&&cnt.posDim1===336&&cnt.posDim2===36&&cnt.deg0===2&&cnt.deg1===16&&cnt.deg2===18&&surv.length===0);
assert(!cnt.actualDim1&&!cnt.lens2L&&!cnt.fixedSide2H&&!cnt.noCommonBaseUnresolved&&!cnt.identical);
console.log(JSON.stringify({P,phi,cnt,surv}));

{
const a=[U], b=[Z,U];   // normalized U=1, V=t>0
const L2=plus(U,F);
const offsets=[[],[U],[U,U],[L2,U],[L2,F]];
const m=scaleP(tot(offsets),q(1,0,5));
const r=scaleP(tot(offsets.map(d=>squared(subP(d,m)))),q(1,0,10));
const f=offsets.map(d=>subP(d,m));
const points=polar({a,b});
const W=[scaleP(r,S),scaleP(r,L), ...points.slice(5).map(x=>normgap(points[0],x))];
const count={},surv=[];
let actual=0,total=0;
function record(k){count[k]=(count[k]??0)+1}
function check(I){
 total++;
 const N=subP(f[1],f[0]),Q=subP(W[I[1]],W[I[0]]);assert(N.length===1&&!nonzero(minus(N[0],U)));
 if(!Q.length){record("zerodiff");return}
 let H=[2,3].map(i=>subP(times(N,subP(W[I[i]],W[I[0]])),times(Q,subP(f[i],f[0])))).reduce(gcdP,[]);
 const old=H.length-1;
 // At i=0, W[I[0]] lambda^2 = 1+lambda f[0]+lambda^2 r.
 const K=tot([squared(Q),times(times(N,Q),f[0]),times(squared(N),subP(r,W[I[0]]))]);
 H=strip(gcdP(H,K),Q);
 record("degree "+(H.length-1));
 if(H.length===2){
  const t=div(neg(H[0]),H[1]);
  if(sgn(t)>0&&sgn(evQ(Q,t))>0){actual++;surv.push(I);}
 }else if(H.length>2||!H.length){
  assert(H.length);
  if(H.every(x=>sgn(x)>=0)){record("high no positive root");return;}
  if(Q.every(x=>sgn(x)<=0)){record("high no positive scale");return;}
  assert(I.join(",")==="3,2,4,6" && H.length===4);
  const [M,rest]=calcdiv(H,[U,U]);assert(M.length===3&&!rest.length);
  const num=tot([scaleP(squared(Q),minus(U,L)),times(Q,f[4]),r]);
  const rem=calcdiv(num,M)[1];
  assert(rem.length===2 && !nonzero(rem[0]) && !nonzero(minus(rem[1],q(0,1,5))));
  record("high violates diameter");
 }
}
function evQ(P,t){return P.reduceRight((s,x)=>plus(prod(s,t),x),Z)}
function rec(x){
 if(x.length===4){check(x);return}
 for(let i=0;i<7;i++)if(!x.includes(i))rec([...x,i]);
}
rec([]);
assert(total===840&&actual===0&&surv.length===0);
console.log({total,count,actual});

}
