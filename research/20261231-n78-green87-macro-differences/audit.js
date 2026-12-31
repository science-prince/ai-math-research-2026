// Independent BigInt interval arithmetic for all profile derivative signs.
"use strict";
const assert=require("node:assert/strict");
const abs=n=>n<0n?-n:n;
function gcd(a,b){a=abs(a);while(b){[a,b]=[b,a%b];}return a;}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g];}
const A=(x,y)=>Q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]), N=x=>[-x[0],x[1]], S=(x,y)=>A(x,N(y));
const M=(x,y)=>Q(x[0]*y[0],x[1]*y[1]), D=(x,y)=>Q(x[0]*y[1],x[1]*y[0]), Lt=(x,y)=>x[0]*y[1]<x[1]*y[0];
const pw=(x,n)=>Q(x[0]**BigInt(n),x[1]**BigInt(n)), sum=x=>x.reduce(A,Q(0)), range=n=>[...Array(n).keys()];
function Log(x) {
  if(Lt(x,Q(1))) {const [a,b]=Log(D(Q(1),x));return [N(b),N(a)];}
  const r=D(S(x,Q(1)),A(x,Q(1)));
  const J=15, a=M(Q(2),sum(range(J).map(j=>D(pw(r,2*j+1),Q(2*j+1)))));
  const b=A(a,D(M(Q(2),pw(r,2*J+1)),M(Q(2*J+1),S(Q(1),pw(r,2)))));
  return [a,b];
}
function Atan(x) {
  const J=10, a=sum(range(J).map(j=>M(Q(j%2?-1:1,2*j+1),pw(x,2*j+1))));
  return [a,A(a,D(pw(x,2*J+1),Q(2*J+1)))];
}
function expLo(x,J=64){
  let r=Q(1),term=Q(1);
  for(let k=1;k<=J;k++){term=D(M(term,x),Q(k));r=A(r,term);}
  return r;
}
const [l0,l1]=Log(Q(2)),[AL,AH]=Atan(Q(1,5)),[BL,BH]=Atan(Q(1,239));
const p0=S(M(Q(16),AL),M(Q(4),BH)), p1=S(M(Q(16),AH),M(Q(4),BL));
const L=Q(693147,1000000),H=Q(693148,1000000),PL=Q(3141592,1000000),PH=Q(3141593,1000000);
assert(Lt(L,l0)&&Lt(l1,H)&&Lt(PL,p0)&&Lt(p1,PH));
assert(Lt(Q(9),D(M(Q(2),PL),H))&&Lt(D(M(Q(2),PH),L),Q(907,100)));
const [ll]=Log(L),[,lh]=Log(H);
assert(Lt(Q(528,1000),D(N(lh),H))&&Lt(D(N(ll),L),Q(53,100)));
assert(Lt(Q(86,1000),S(Q(1),D(A(Q(1),lh),L)))&&Lt(S(Q(1),D(A(Q(1),ll),H)),Q(87,1000)));
assert(Lt(Q(100000000,66),expLo(D(pw(PL,2),H))));
let fact=1n,small=Q(0);
for(let k=1;k<=6;k++){fact*=BigInt(k);small=A(small,D(Q(k%2===1?1:-1,fact),S(Q(k),Q(528,1000))));}
const grid=1000000n, ceilGrid=x=>Q((grid*x[0]+x[1]-1n)/x[1],grid);
let tail=ceilGrid(D(Q(1),expLo(Q(9))));
for(let i=20;i<60;i++){
  const x=Q(i,20);
  tail=A(tail,ceilGrid(D(Q(1,10),M(pw(x,2),expLo(pw(x,2))))));
}
assert(Lt(M(Q(5),H),S(A(small,Q(100,53)),tail)));
const pref=D(M(M(A(Q(100,47),Q(3,8)),Q(5,3)),Q(3,2)),M(Q(3),Q(693,1000)));
assert(Lt(pref,Q(301,100))); // no numerical Gamma evaluation
const K=[908,914,931,959,995,1040,1093,1152,1216,1284,1357,1433,1512,1593,1676].map(BigInt);
K.forEach((q,j)=>assert(Lt(A(pw(A(Q(j),Q(87,1000)),2),pw(Q(907,100),2)),pw(Q(q,100),2))));
let up=1n,down=1n;
for(let r=0;r<=15;r++){
  const R=BigInt(r), pole=100000000n-66n*2n**R;
  const left=50n*602n*66n*up*1000n**R;
  const right=49n*5n*down*100n**(R+1n)*pole;
  assert(pole>0n&&left<right);
  if(r===15)console.log("r=15 exact cross products",left.toString(),right.toString());
  up*=K[r]||1n;down*=86n+1000n*R;
}
console.log("BigInt independent endpoints, integral enclosure (mesh 1/20), and all 16 exact derivative signs PASS.");