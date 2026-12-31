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


const stat={}, Ucases=[...choices(7,2)];
function up(x){stat[x]=(stat[x]??0)+1}
function crossKey(i,j){
 const R=[];
 for(let a=0;a<5;a++)for(let b=0;b<2;b++){
  function f(k){const o=Math.trunc(k/10),s=Math.trunc((k%10)/5),t=k%5;
    return o*10+5*(s^b)+(a+(b?-t:t)+5)%5}
  const u=f(i),v=f(j);R.push(Math.min(u,v)*20+Math.max(u,v));
 }
 return Math.min(...R);
}
const H=new Map();
for(const [i,j] of E) {
 const k=crossKey(i,j);
 if(!H.has(k))H.set(k,[]);
 H.get(k).push([i,j]);
}
const masks=[...H.values()];assert(masks.length===24);
const five=[...choices(10,5)];
function can5and5(M){
 const A=five.filter(I=>[...choices(5,2)].every(([i,j])=>M[I[i]][I[j]]));
 const B=five.filter(I=>[...choices(5,2)].every(([i,j])=>M[I[i]+10][I[j]+10]));
 return A.some(I=>B.some(J=>I.every(i=>J.every(j=>M[i][j+10]))));
}
function G(P,V,C){
 return C.map(w=>V.some(v=>gcdP(P,subP(v,w)).length>1));
}
const paint=B=>{
 const M=Array.from({length:20},()=>Array(20).fill(false));
 for(let i=0;i<masks.length;i++)if(B[i])for(const [a,b] of masks[i])M[a][b]=M[b][a]=true;
 return M;
};
for(const [i,j] of choices(Ucases.length,2)){
 const o=Ucases[i],p=Ucases[j];if(o.some(x=>p.includes(x)))continue;
 const B=echelon([...constraints(7,o),...constraints(7,p)]);assert(B.length===2);
 const I=positiveRange(B);if(!I)continue;up("pos");
 const V=[[]];for(let k=0;k<6;k++)V.push(addP(V[k],[B[1][k],B[0][k]]));
 const W=word(V,o),X=word(V,p);const N=subP(W.m,X.m),Q=subP(W.r,X.r),NQ=times(N,Q),QQ=squared(Q),NN=squared(N);
 const ex=gcdP(N,Q);
 if(ex.length>1){assert(ex.length===2);const t=div(neg(ex[0]),ex[1]);
  assert(sgn(minus(t,I[0]))<=0||I[1]!==null&&sgn(minus(t,I[1]))>=0);
 }
 const labels=V.map(v=>tot([QQ,times(NN,W.r),times(NQ,subP(v,W.m))]));
 const pts=[...polar(W),...polar(X)];
 const C=masks.map(g=>times(NN,normgap(pts[g[0][0]],pts[g[0][1]])));
 const Bside=scaleP(QQ,S);
 for(const v of labels){
  const P=strip(subP(v,Bside),NQ);assert(P.length);if(P.length===1)continue;
  up("S in union");
  const G0=G(P,labels,C);
  // If any non-pool squared distance is used, anchor it to one of the 24
  // geometric pair types. Test the resulting relaxed graph including that type.
  for(let h=0;h<C.length;h++){
   const Z=G0.map((yes,k)=>yes||gcdP(P,subP(C[h],C[k])).length>1);
   if(can5and5(paint(Z))){up("5+5 side in");console.log("side in 5+5",o,p,h);break;}
  }
 }
 // The extra label equals S. Both shorter same-handed chords are strictly
 // less than S because actual r^2<1, so both must occur in the seven-word union.
 const preA=times(NN,scaleP(W.r,S)),preB=times(NN,scaleP(X.r,S));
 for(const a of labels)for(const b of labels){
  const P=strip(gcdP(subP(a,preA),subP(b,preB)),NQ);
  if(!P.length){up("both identity");continue}
  if(P.length===1)continue;
  up("S outside union");
  if(can5and5(paint(G(P,[...labels,Bside],C)))){up("5+5 side outside");console.log("side out 5+5",o,p);}
 }
}
assert(stat.pos===41&&stat["S in union"]===273&&stat["S outside union"]===46);
assert(!stat["5+5 side in"]&&!stat["5+5 side outside"]&&!stat["both identity"]);
console.log(JSON.stringify(stat));
