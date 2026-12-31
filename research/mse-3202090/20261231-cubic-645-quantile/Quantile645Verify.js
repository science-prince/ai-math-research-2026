#!/usr/bin/env node
/* Independent rational verifier: using log x = sum (1-1/x)^j/j.
   No q enumeration, no Lean. */
'use strict';
const gcd=(a,b)=>{a=a<0n?-a:a;while(b){const r=a%b;a=b;b=r;}return a;};
class Q{
  constructor(n,d=1){n=BigInt(n);d=BigInt(d);if(d===0n)throw Error('division');if(d<0n){n=-n;d=-d;}const g=gcd(n,d);this.n=n/g;this.d=d/g;}
  add(t){return new Q(this.n*t.d+t.n*this.d,this.d*t.d);}
  neg(){return new Q(-this.n,this.d);}
  sub(t){return this.add(t.neg());}
  mul(t){return new Q(this.n*t.n,this.d*t.d);}
  div(t){return new Q(this.n*t.d,this.d*t.n);}
  lt(t){return this.n*t.d<t.n*this.d;}
  eq(t){return this.n===t.n&&this.d===t.d;}
  floor(){const k=this.n/this.d;return this.n<0n&&this.n%this.d?k-1n:k;}
  show(){return this.n.toString()+'/'+this.d.toString();}
  approx(){return Number(this.n*1000000000000n/this.d)/1e12;}
}
const q=(n,d)=>new Q(n,d);
const ck=(s,b)=>{if(!b)throw Error(s);};
const zero=q(0), one=q(1), two=q(2);
function series(u){
  const w=one.sub(one.div(u));
  let lo=zero, t=w;
  for(let j=1;j<=54;j++){lo=lo.add(t.div(q(j)));t=t.mul(w);}
  return [lo,lo.add(t.div(q(55)).div(one.sub(w)))];
}
function logB(a){
  if(a.lt(one)){const [l,h]=logB(one.div(a));return[h.neg(),l.neg()];}
  let k=0;
  while(!a.lt(two)){a=a.div(two);k++;}
  const [l,h]=series(a),[l2,h2]=series(two);
  return[l.add(q(k).mul(l2)),h.add(q(k).mul(h2))];
}
function expLower(a){let t=one,b=one; for(let j=1;j<=25;j++){t=t.mul(a).div(q(j));b=b.add(t);}return b;}
const T=645n,M=12045n,K0=9851n,L=q(6),X=q(6469,1000),base=q(7909,1000),
  r=q(53,8),s=q(573,5000),rho=q(129,10),mu=q(103,200),E=q(601,200),
  A=q(1579,500),C=q(279,50),B=q(247,500),a=q(3951,500);
const rp=r.add(one.div(X)),sp=s.add(L.div(q(M))),density=rp.mul(sp).mul(base).div(L);
ck('x0',X.lt(logB(q(T))[0]));
ck('branch log bound',q(3).div(one.sub(q(1,T)).sub(q(1,T*T))).lt(E));
ck('lambda facts',one.add(q(1,3n*T*T)).lt(q(1001,1000))&&q(1001,1000n*T**13n).lt(q(1,100))&&q(3003,990).lt(q(4))&&q(5,T**13n).lt(q(1,1000))&&q(5,T**13n).lt(q(14,T))&&q(2).lt(q(T**15n)));
ck('real log and norm factors',one.add(q(1,3n*T)).lt(q(T))&&q(16).lt(q(T**3n,8))&&q(17,16).mul(q(5,4)).mul(q(5,4)).lt(two)&&logB(two)[1].lt(q(7,10)));
ck('m cutoff',q(M).lt(q(T).mul(q(9).mul(X).sub(q(2101,1000))).div(E)));
ck('shapes and rank',q(M).mul(X).div(base).floor()===K0&&q(42).lt(r.mul(X))&&L.lt(r.mul(s).mul(base))&&rp.lt(q(7))&&sp.lt(one)&&L.lt(one.sub(L.div(base)).mul(q(M)).mul(X)));
ck('new capacity',one.lt(density)&&q(3,4).sub(q(19,72).div(density)).lt(B)&&q(35).mul(B).lt(q(20)));
ck('arch A',rho.mul(E).mul(base).mul(r.add(sp.div(X))).div(q(T)).lt(A));
ck('width exp',base.mul(r.add(sp.div(X))).div(two).lt(expLower(q(3269,1000))));
ck('small factors',K0<10370n&&logB(q(10370))[1].lt(q(37,4))&&logB(q(62220))[1].lt(q(221,20)));
ck('scaled second log',mu.mul(L).mul(logB(rho)[1]).lt(a)&&q(67,10n*M).lt(one.sub(a.div(base)))&&logB(q(M))[1].lt(q(77,50).mul(X))&&q(4).lt(X)&&logB(X)[1].lt(two)&&logB(q(20))[1].lt(q(3))&&a.add(q(3)).add(q(-79,25).mul(X)).lt(zero));
const V=[[135,218,269,309,344,374,402,428,452,475,496],[406,446,480,511,539,564,588,611,632,653,672],[676,702,725,748,769,790,809,828,846,863,880]];
const Btab=[[111705,-225433,-504057,-749287,-970637,-1173182,-1360285,-1534197,-1696576,-1848751,-1991685],[1005340,843204,696584,562667,439606,326078,220956,123422,32894,-51320,-129523],[2792609,2727030,2667924,2614688,2566921,2524165,2486188,2452606,2423227,2397839,2376174]];
let rowSum=zero;
for(let i=0;i<3;i++){
  for(let j=0;j<=10;j++){
    const d=q(j,10), v=q(V[i][j],1000), tau=q(2*i+1,2);
    const u=A.mul(tau).add(two.mul(d).div(v));
    const upper=two.mul(d).mul(logB(v)[1].sub(one)).add(u.mul(u).div(q(4).mul(C)));
    ck('certified node '+i+' '+j,upper.lt(q(Btab[i][j],1000000)));
    if(j)ck('decreasing row',Btab[i][j]<Btab[i][j-1]);
    rowSum=rowSum.add(q(Btab[i][j],j===0||j===10?20000000:10000000));
  }
  rowSum=rowSum.add(q(Btab[i][0]-Btab[i][10],1000000n*K0));
}
const row=rowSum.div(q(3)),col=C.mul(density).mul(q(22,63)),norm=q(8).mul(B).mul(base).mul(sp),
  w=q(3269,1000).add(q(3,2)).add(q(39,4n*K0)),sm=q(221,10n*K0).add(q(1,3n*K0*K0));
const budget=row.add(col).add(norm).add(w).add(sm),up=q(109767,10000),
  sigma=one.sub(one.sub(mu).mul(one.sub(mu)).div(two)),
  lower=sigma.mul(L).sub(one).mul(q(2557,1000));
ck('reported row decimal',row.lt(q(602609799,1000000000)));
ck('terminal',q(2557,1000).lt(logB(rho)[0])&&budget.lt(up)&&up.lt(lower)&&lower.sub(up).eq(q(155561,40000000)));
let tests=0;
for(let y=1;y<=16;y++)for(let x=1;x<=20;x++)for(let k=1;6*k<=x*y;k++){
  let score=0;
  for(let j=0;j<3*k;j++)score+=(5-2*Math.floor(j/k))*(x-1-2*Math.floor(j/y));
  ck('extremal strips',y*score<=9*k*x*y-19*k*k);
  tests++;
}
const cap=T**3n, grid=(cap-2n)/24n, removed=(675n**3n-2n)/24n-grid;
ck('counts',cap===268336125n&&grid===11180671n&&removed===1633782n);
console.log('33 exact tangent entries, 3 monotone rows, signed capacity regressions',tests);
console.log('row/column/norm/width/small:',row.approx(),col.approx(),norm.approx(),w.approx(),sm.approx());
console.log('terminal:',budget.approx(),'<',up.show(),'<',lower.show(),'strict margin at least',lower.sub(up).show());
console.log('q cutoff',cap.toString(),'grid lanes',grid.toString(),'removed',removed.toString());
console.log('PASS: independent positive-series rational replay, no q test and no Lean.');
