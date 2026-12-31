"use strict";
const assert=require("node:assert/strict");
// An independent rational/log implementation; data are the manuscript's exact grid.
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;}
class Q{
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);assert(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);this.n=n/g;this.d=d/g;}
 a(x){x=q(x);return new Q(this.n*x.d+x.n*this.d,this.d*x.d);}
 s(x){x=q(x);return new Q(this.n*x.d-x.n*this.d,this.d*x.d);}
 m(x){x=q(x);return new Q(this.n*x.n,this.d*x.d);}
 dby(x){x=q(x);return new Q(this.n*x.d,this.d*x.n);}
 p(k){return new Q(this.n**BigInt(k),this.d**BigInt(k));}
 lt(x){x=q(x);return this.n*x.d<x.n*this.d;}
 lte(x){return !q(x).lt(this);}
 text(){return this.n.toString()+"/"+this.d.toString();}
}
function q(x){if(x instanceof Q)return x;if(typeof x==="number"||typeof x==="bigint")return new Q(x);const v=x.split("/");return new Q(v[0],v[1]??1);}
function sum(xs){return xs.reduce((a,b)=>a.a(b),q(0));}
const zero=q(0),one=q(1),two=q(2);
function dyad(z){ const h=one.s(one.dby(z)); let term=one, val=zero;
 for(let j=1;j<=112;j++){term=term.m(h);val=val.a(term.dby(j));}
 return [val,val.a(term.m(h).dby(q(113).m(one.s(h))))];
}
const logTwo=dyad(two);
function logInt(y){let z=q(y),n=0;assert(zero.lt(z));
 while(z.lt(one)){z=z.m(two);n--;}
 while(!z.lt(two)){z=z.dby(two);n++;}
 const b=dyad(z);return n>=0?[b[0].a(logTwo[0].m(n)),b[1].a(logTwo[1].m(n))]
                            :[b[0].a(logTwo[1].m(n)),b[1].a(logTwo[0].m(n))];
}
const L=5,T=590,m=10856,K=9546,R=35;
const x=q("159503/25000"),ell=q("1503/500"),rho=q("279/20"),mu=q("11/20"),c=q("1451/200"),r=q("53301/10000"),s=q("1297/10000"),a=q("69/20"),b=q("193/100"),A=q("27591/10000"),as=q("906/125");
assert(128<T**3&&x.lt(logInt(T)[0])&&q(4).lt(x));
assert(q(3).dby(one.s(q(1).dby(T)).s(q(1).dby(T*T))).lt(ell));
assert(one.a(q(1).dby(3*T*T)).lt("1001/1000"));
assert(q("1001/1000").dby(q(T).p(13)).lt("1/100"));
assert(q(3).m("1001/1000").dby("99/100").lt(4));
assert(q(5).dby(q(T).p(13)).lt("1/1000")&&q(2).lt(q(T).p(15)));
assert(q(m).lt(q(T).m(x.m(9).s("2101/1000")).dby(ell)));
assert(logInt(2)[1].lt("7/10")&&q("17/16").m(q("5/4").p(2)).lt(2));
assert(q("1/3").lte(mu)&&mu.lte(one)&&one.lt(rho));
assert(q(R-1).lt(r.m(x))&&q(K).lt(q(m).m(x).dby(c)));
assert(q(L).lt(r.m(s).m(c))&&q(L).dby(c).a(q(L).dby(q(m).m(x))).lt(one));
const rp=r.a(one.dby(x)),sp=s.a(q(L).dby(m)),shape=rp.m(sp).m(c).dby(L);
assert(one.lt(shape)&&rp.lt(6)&&sp.lt(one));
const g=q("3/5").s(one.dby(shape.m(5)));assert(zero.lt(g)&&g.lt("41/100")&&q(30).m(g).lt(13));
const beta=sp.dby(R-1), colSquare=q(R+1).dby(3*(R-1)),colAbs=q(R).dby(2*(R-1)).a(beta.dby(2));
assert(beta.lt("1/2")&&q("1/3").lte(colSquare));
assert(mu.m(L).m(logInt(rho)[1]).lt(as));
assert(q("67/10").lt(one.s(as.dby(c)).m(m)));
assert(logInt(m)[1].lt(x.m("3/2"))&&logInt(4)[1].lt(2)&&logInt(13)[1].lt(3));
assert(as.a(3).a(x.m(q(2).a("3/2").s("67/10"))).lt(0));
const w=c.m(r.a(sp.dby(x)));
assert(rho.m(ell).m(w).dby(T).lt(A));
const tangentSeeds=[[1,2810,5463,7983,10387,12691,14906,17041,19105,21104,23044,24930,26767,28557,30305,32012,33683,35319,36922,38494,40037],[1,9467,15509,20330,24463,28137,31479,34566,37447,40160,42730,45178,47521,49770,51936,54028,56052,58015,59922,61778,63586],[53580,58044,61945,65454,68671,71657,74457,77101,79613,82011,84309,86518,88649,90709,92704,94641,96524,98357,100000,100000,100000]];
const exactTable=[[0,-455667,-775667,-1046069,-1285020,-1501062,-1699183,-1882644,-2053743,-2214182,-2365270,-2508043,-2643341,-2771856,-2894172,-3010783,-3122113,-3228533,-3330365,-3427896,-3521380],[0,-318440,-526323,-698150,-847716,-981237,-1102247,-1213024,-1315155,-1409809,-1497880,-1580073,-1656962,-1729017,-1796635,-1860152,-1919860,-1976010,-2028823,-2078496,-2125203],[554074,495832,444786,399718,359786,324369,292989,265265,240884,219587,201152,185391,172138,161249,152595,146061,141546,138956,138200,138200,138200]];
let checks=0;
for(let tau=0;tau<3;tau++)for(let i=0;i<=20;i++){
 const d=q(i).dby(20),t=q(tangentSeeds[tau][i]).dby(100000),b1=A.m(tau).s(a).a(d.m(2).dby(t));
 assert(zero.lt(t)&&t.lte(one));
 let v=zero;
 if(zero.lt(b1))v=b1.lte(b.m(2))?b1.p(2).dby(b.m(4)):b1.s(b);
 const upper=d.m(2).m(logInt(t)[1].s(one)).a(v);
 assert(upper.lte(q(exactTable[tau][i]).dby(1000000)));
 if(i)assert(exactTable[tau][i]<=exactTable[tau][i-1]);checks++;
}
let J=zero;
for(let tau=0;tau<3;tau++){
 const row=exactTable[tau],b0=q(row[0]+row[20]).a(sum(row.slice(1,20)).m(2)).dby(40).a(q(row[0]-row[20]).dby(K)).dby(1000000);
 J=J.a(b0.m(tau===0?1:2).dby(5));
}
J=J.a(shape.m(a.m(colAbs).a(b.m(colSquare))));
const rhs=q(2).m(logInt(L*K)[1]).dby(K).a(q(2).dby(L*K*K))
 .a(logInt(w.dby(2))[1]).a("3/2").a(logInt(K)[1].a("1/2").dby(K))
 .a(J).a(g.m(8).m(c).m(sp));
const sigma=one.s(one.s(mu).p(2).dby(2)),lhs=sigma.m(L).s(1).m(logInt(rho)[0]);
assert(rhs.lt("1841/200"));assert(q("23019/2500").lt(lhs));assert(q("1841/200").lt("23019/2500"));
function floorTo(x,n){return (x.n*BigInt(n)/x.d).toString();}
console.log(JSON.stringify({status:"INDEPENDENT_EXACT_RATIONAL_SUCCESS",method:"log z from -log(1-h) on [1,2) plus exact dyadic normalization",checks,T,qUpper:T**3,grid:Math.floor((T**3-1-25)/24)+1,rhsFloorMillion:floorTo(rhs,1e6),lhsFloorMillion:floorTo(lhs,1e6),strictRhsUpper:"9.205",strictLhsLower:"9.2076"}));
