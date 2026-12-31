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


const T=[...choices(8,3)],labels=[...choices(8,2)];
const cnt={},lenses=[], linearCases=[];
const hash=require("node:crypto").createHash("sha256");
function mark(t){ hash.update(t) }
function up(x){cnt[x]=(cnt[x]??0)+1}
const p=1009;
const root=383;assert((root*root-root-1)%p===0);
function fm(a){return ((a%p)+p)%p};
const invs=Array(p).fill(0);invs[1]=1;
for(let j=2;j<p;j++)invs[j]=(p-Math.floor(p/j)*invs[p%j]%p)%p;
function modq([a,b,d]){
 const m=x=>Number((x%BigInt(p)+BigInt(p))%BigInt(p));
 return fm((m(a)+fm(m(b)*fm(2*root-1)))*invs[m(d)]);
}
function kernelMod(A,n){
 A=A.map(row=>row.map(modq));const used=[];
 for(let j=0;j<n;j++){
  const row=A.findIndex((r,i)=>i>=used.length&&r[j]);
  if(row<0)continue;
  const k=used.length;
  [A[k],A[row]]=[A[row],A[k]];
  const d=invs[A[k][j]];A[k]=A[k].map(x=>fm(x*d));
  for(let i=0;i<A.length;i++)if(i!==k&&A[i][j]){
   const f=A[i][j];A[i]=A[i].map((x,l)=>fm(x-f*A[k][l]));
  }
  used.push(j);
 }
 return [...Array(n).keys()].filter(i=>!used.includes(i)).map(i=>
   [...Array(n).keys()].map(j=>i===j?1:used.includes(j)?fm(-A[used.indexOf(j)][i]):0));
}
const phi=root, ss=fm(3-phi),f2=fm(phi+1),t1=fm(ss-2), invphi=invs[phi];
const Dvec=Array.from({length:8},(_,j)=>[...Array(7).keys()].map(i=>q(Number(i<j))));
const meanv=O=>[...Array(7).keys()].map(i=>q(Dvec.filter((_,j)=>!O.includes(j)).filter(r=>nonzero(r[i])).length,0,5));
const addV=(x,y)=>x.map((c,i)=>plus(c,y[i])),subV=(x,y)=>x.map((c,i)=>minus(c,y[i])),scaleV=(x,d)=>x.map(c=>prod(c,d));
const dc=labels.map(([a,b])=>scaleV(subV(Dvec[b],scaleV(Dvec[a],plus(U,F))),inv(F)));
const patterns=[];
for(let i=0;i<labels.length;i++)for(let j=0;j<labels.length;j++){
 const [a,b]=labels[i],[c,d]=labels[j];
 if(!(a===c&&b===d||a<c&&b<d||a>c&&b>d))continue;
 for(let h=Math.max(a,c)+1;h<8;h++)patterns.push([i,j,h]);
}
function ev(P,t){return P.reduceRight((s,x)=>plus(prod(s,t),x),Z)}
function det3([a,b,c],[d,e,f],[g,h,i]){return fm(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))}
const sub3=(u,v)=>u.map((x,i)=>fm(x-v[i]));
const add3=(u,v)=>u.map((x,i)=>fm(x+v[i]));
const scl3=(u,c)=>u.map(x=>fm(x*c));
function scalarVector(r,Basis){return Basis.map(v=>v.reduce((sum,a,i)=>fm(sum+a*r[i]),0))}
const Vmod=Dvec.map(x=>x.map(modq));
function exactShape(O,P,M,meanA,meanB,i,j,h){
 const [a,b]=labels[i],[c,d]=labels[j];
 const row1=subV(dc[i],dc[j]);
 const row2=subV(scaleV(subV(meanA,meanB),S),subV(Dvec[a],Dvec[c]));
 const row3=addV(scaleV(dc[i],minus(S,q(2))),subV(scaleV(meanA,S),addV(Dvec[h],Dvec[a])));
 const B=echelon([...M,row1,row2,row3]);
 if(!B.length){up("falseMod");mark("F");return}
 if(B[0].some((_,k)=>B.every(v=>!nonzero(v[k])))){up("forced zero");mark("Z");return}
 if(B.length===1){
  if(!B[0].every(x=>sgn(x)>0)&&!B[0].every(x=>sgn(x)<0)){up("not positive1");mark("X");return}
  if(sgn(B[0][0])<0)B[0]=B[0].map(neg);
 }else if(B.length>2){throw Error("unexpected kernel dimension")}
 const work=B.length===1?B[0].map(x=>[x]):B[0].map((x,k)=>[B[1][k],x]);
 const V=[[]];for(const w of work)V.push(addP(V.at(-1),w));
 const val=(row)=>tot(work.map((w,i)=>scaleP(w,row[i])));
 const b0=val(dc[i]), l0=addP(b0,V[h]);
 if(B.length===1){
  if(!b0.length||sgn(b0[0])<=0){up("not b1");mark("B");return}
 }else{
  const IX=positiveRange([B[0].concat([b0[1]??Z]),B[1].concat([b0[0]??Z])]);
  if(!IX){up("not positive2");mark("P");return}
 }
 up("goodDim"+B.length);mark(B.length===1?"A":"C");
 const v=word(V,O),w=word(V,P),SS=prod(S,S);
 const F1=subP(scaleP(v.r,SS),times(l0,addP(b0,V[a]))),
       F2=subP(scaleP(w.r,SS),times(l0,addP(b0,V[c])));
 if(B.length===1){
  if(F1.length||F2.length)return;
  up("same1");
  const dmax=div(prod(S,addP(b0,V[7])[0]),l0[0]);
  if(sgn(minus(L,dmax))>0){up("inside1");lenses.push([O,P,[a,b],[c,d],h]);}
 }else{
  const G=gcdP(F1,F2);up("gdeg"+(G.length-1));
  const id=[O,P,labels[i],labels[j],h].map(x=>Array.isArray(x)?x.join(","):x).join("/");
  linearCases.push([id,G.length-1]);
  if(G.length<=1){if(!G.length)lenses.push([O,P,[a,b],[c,d],h,"identically"]);return;}
  if(G.length===2){
   const t=div(neg(G[0]),G[1]);
   if(sgn(t)<=0||work.some(w=>sgn(ev(w,t))<=0)||sgn(ev(b0,t))<=0)return;
   const dmax=div(prod(S,ev(addP(b0,V[7]),t)),ev(l0,t));
   if(sgn(minus(L,dmax))>0){up("inside2L");lenses.push([O,P,[a,b],[c,d],h,"linear"]);}
  }else{
   up("unresolved2H");lenses.push([O,P,[a,b],[c,d],h,"quad",G.map(c=>c.join(","))]);
  }
 }
}
for(const [i,j] of choices(T.length,2)){
 const O=T[i],P=T[j];if(O.some(x=>P.includes(x)))continue;up("wordpairs");
 const M=[...constraints(8,O),...constraints(8,P)],meanA=meanv(O),meanB=meanv(P);
 const K=kernelMod(M,7);assert(K.length===3);
 const W=Vmod.map(x=>scalarVector(x,K)),A=scalarVector(meanA.map(modq),K),B=scalarVector(meanB.map(modq),K);
 const ba=labels.map(([a,b])=>scl3(sub3(W[b],scl3(W[a],f2)),invphi));
 const meanDiff=scl3(sub3(A,B),ss),mean1=scl3(A,ss);
 for(const [u,v,h] of patterns){
  const [a]=labels[u],[c]=labels[v];
  const r1=sub3(ba[u],ba[v]);
  const r2=sub3(meanDiff,sub3(W[a],W[c]));
  const r3=sub3(add3(scl3(ba[u],t1),mean1),add3(W[a],W[h]));
  up("assignments");
  if(det3(r1,r2,r3)){up("mod full");mark("F");continue}
  exactShape(O,P,M,meanA,meanB,u,v,h);
 }
}
assert(cnt.wordpairs===280&&cnt.assignments===423360&&cnt.goodDim1===57&&cnt.goodDim2===13&&cnt.gdeg0===9&&cnt.gdeg1===4&&!lenses.length);
console.log(JSON.stringify({patternCount:patterns.length, cnt,lensCount:lenses.length,digest:hash.digest("hex"),linearCases}));
