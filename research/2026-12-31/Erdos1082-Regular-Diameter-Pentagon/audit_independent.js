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
const positiveLine=v=>v.every(x=>sgn(x)===1)||v.every(x=>sgn(x)===-1);
const supportZero=B=>Array.from({length:B[0].length},(_,i)=>i)
    .some(i=>B.every(v=>!nonzero(v[i])));
let pairs=[];
for(const [i,j] of choices(6,2)){
 const R=[...constraints(6,[i]),...constraints(6,[j])];
 const B=echelon(R);
 // All higher-dimensional kernels in this short table have a forced zero.
 if(!supportZero(B)){assert(B.length===1);if(positiveLine(B[0]))pairs.push([i,j].join(','));}
}
assert(pairs.join(';')==='0,3;2,5');
let rank6=0,rank5=0;
for(let j=0;j<7;j++)for(const M of match([...Array(7).keys()].filter(i=>i!==j))){
 const R=M.flatMap(o=>constraints(7,o));
 if(nonzero(det(R))){rank6++;continue}
 let ker;
 for(let i=0;i<6&&!ker;i++){
  const C=Array.from({length:6},(_,k)=>{
   const x=det(R.filter((_,a)=>a!==i).map(v=>v.filter((_,b)=>b!==k)));
   return k%2?neg(x):x;
  });
  if(C.some(nonzero))ker=C;
 }
 assert(ker && !positiveLine(ker));rank5++;
}
assert(rank6===67&&rank5===38);
const S=minus(q(3),F),L=plus(q(2),F);
{
 const c=[q(-1),minus(U,F),Z,minus(F,U),U];
 const h=[minus(q(2),F),S,plus(U,F),L,q(4)];
 let equal=0;
 for(const [i,j] of choices(5,2))for(const [a,b] of choices(5,2)){
   const v=minus(c[j],c[i]),w=minus(h[b],h[a]);
   const sum=plus(plus(prod(w,w),prod(L,prod(prod(v,c[i]),w))),prod(L,prod(prod(v,v),minus(U,h[a]))));
   if(!nonzero(sum))equal++;
 }
 assert(equal===0);
}
console.log({rank6,rank5,pairs,halfSectorDoubleMatches:0});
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
let admissible=0,exceptionExclusions=0,deg={},cl={};
const Om=[...choices(7,2)];
for(const [i,j] of choices(Om.length,2)){
 const O=Om[i],P=Om[j];
 if(O.some(x=>P.includes(x)))continue;
 const B=echelon([...constraints(7,O),...constraints(7,P)]);assert(B.length===2);
 const range=positiveRange(B);if(!range)continue;
 admissible++;
 const V=[[]];for(let i=0;i<6;i++)V.push(addP(V[i],[B[1][i],B[0][i]]));
 const W=word(V,O),X=word(V,P),N=subP(W.m,X.m),Q=subP(W.r,X.r);
 assert(N.length&&Q.length);
 const G=gcdP(N,Q);
 if(G.length>1){
  assert(G.length===2);
  const root=div(neg(G[0]),G[1]);
  assert(sgn(minus(root,range[0]))<=0 || range[1]!==null&&sgn(minus(root,range[1]))>=0);
  exceptionExclusions++;
 }
 const NN=squared(N),QQ=squared(Q),NQ=times(N,Q);
 const D=V.map(w=>tot([QQ,times(NN,W.r),times(NQ,subP(w,W.m))]));
 const A=D.map(d=>strip(subP(d,scaleP(QQ,S)),NQ));
 const pts=[...polar(W),...polar(X)];
 // No D5 orbit compression: all vertex pairs are generated literally.
 const edgeData=E.map(([i,j])=>times(NN,normgap(pts[i],pts[j])));
 for(let t of A){
  assert(t.length!==0);
  const d=t.length-1;deg[d]=(deg[d]??0)+1;
  if(!d)continue;
  const seen=new Map();
  const M=Array.from({length:20},()=>Array(20).fill(false));
  E.forEach(([i,j],k)=>{
   const pol=edgeData[k], actual=pol.map(x=>x.join(",")).join(";");
   let yes=seen.get(actual);
   if(yes===undefined){yes=D.some(lbl=>gcdP(t,subP(lbl,pol)).length>1);seen.set(actual,yes);}
   if(yes)M[i][j]=M[j][i]=true;
  });
  const h=clique(M);cl[h]=(cl[h]??0)+1;assert(h<=5);
 }
}
assert(admissible===41&&exceptionExclusions===22);
assert(JSON.stringify(deg)===JSON.stringify({0:14,1:28,2:182,4:63}));
assert(JSON.stringify(cl)===JSON.stringify({1:126,2:133,5:14}));
console.log({admissible,exceptionExclusions,deg,cl,checkedEdgePairsPerGraph:E.length});
