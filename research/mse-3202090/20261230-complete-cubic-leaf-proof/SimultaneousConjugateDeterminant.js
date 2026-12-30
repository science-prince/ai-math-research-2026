"use strict";
// Independent exact atanh log enclosures, with rational divisions throughout.
function gcd(a,b){a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a;}
class R {
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("den");const g=gcd(n,d);this.n=n/g;this.d=d/g;}
 add(b){return new R(this.n*b.d+b.n*this.d,this.d*b.d);}
 sub(b){return new R(this.n*b.d-b.n*this.d,this.d*b.d);}
 mul(b){return new R(this.n*b.n,this.d*b.d);}
 div(b){return new R(this.n*b.d,this.d*b.n);}
 pow(k){k=BigInt(k);return new R(this.n**k,this.d**k);}
 lt(b){return this.n*b.d<b.n*this.d;}
 eq(b){return this.n===b.n&&this.d===b.d;}
 toString(){return this.d===1n?String(this.n):this.n+"/"+this.d;}
}
const f=(n,d)=>new R(n,d),one=f(1),two=f(2),T=4455n,Q=88448270253n,CHECKED=323448270253n;
function logUnit(w){
 const z=w.sub(one).div(w.add(one)),z2=z.pow(2);
 let a=z,s=f(0);
 for(let i=0;i<62;i++){s=s.add(a.div(f(2*i+1)));a=a.mul(z2);}
 const lo=s.mul(two),hi=lo.add(a.mul(two).div(f(125)).div(one.sub(z2)));
 return [lo,hi];
}
function logBounds(v){
 let n=0;
 while(!v.lt(two)){v=v.div(two);n++;}
 if(v.lt(one))throw Error("log domain");
 const a=logUnit(v),b=logUnit(two);
 return [a[0].add(f(n).mul(b[0])),a[1].add(f(n).mul(b[1]))];
}
const loglt=(v,y)=>logBounds(v)[1].lt(y),loggt=(v,y)=>y.lt(logBounds(v)[0]);
let records=0;
function ok(x){if(!x)throw Error("check "+records);records++;}
const w=f(1000001,1000000),u=one.add(f(1,3n*T*T));
ok(T**3n<Q&&loggt(f(T),f(8)));
ok(loglt(f(30001,2),f(10)));
ok(loggt(f(9999,2000).mul(f(Q)),f(26)));
ok(one.div(one.sub(f(1,T*T))).lt(w)&&w.div(f(T)).lt(f(1,4400)));
ok(f(3).mul(w).div(one.sub(f(1,4400))).add(w.pow(2).div(f(T)).div(one.sub(f(1,4400**2)))).lt(f(3002,1000)));
ok(f(3,2).div(one.sub(f(1,T))).add(one.div(one.sub(f(1,T*T)))).lt(f(2501,1000)));
ok(f(2998,1000).lt(f(3).div(u).sub(f(2501,1000n*T))));
ok(f(3).mul(u).div(one.sub(u.div(f(T**13n)))).lt(f(4))&&f(2,T**15n).lt(one)&&f(5,T**13n).lt(f(1,1000)));
ok(f(3).add(f(1,26000)).div(f(2998,1000)).lt(f(1002,1000))&&f(1002,1000).mul(f(3002,1000)).lt(f(301,100)));
ok(f(185).add(f(20,26)).lt(f(186))&&12*185>2200&&110*26*8>22000);
ok(f(97,8).mul(f(186,2200)).lt(f(51,50).pow(2)));
ok(f(97,8).mul(f(500)).lt(f(6100))&&f(6100,T**13n).lt(one)&&6100*3<20000&&loggt(f(3),one));
ok(loglt(f(20000),f(10))&&loggt(f(20),f(299,100))&&loglt(f(20),f(3))&&100*26*8>80);
ok(loglt(f(22000),f(11))&&f(23,44000).lt(f(1,1000)));
ok(loglt(f(12*15000).add(f(186,8)).div(f(220)),f(6799,1000)));
ok(loglt(f(40*22000),f(14))&&f(28,22000).lt(f(2,1000)));
ok(f(20).mul(f(3002,1000n*T)).lt(f(2*8,1000)));
const rhs=f(2,1000).add(f(83,10)).add(f(17,550).mul(f(97,8).mul(f(602,10)).add(f(186).mul(f(4002,1000)))));
const lhs=f(19).mul(f(299,100)),gap=lhs.sub(rhs);
ok(rhs.eq(f(5387118,100000))&&gap.eq(f(293882,100000))&&rhs.lt(lhs));
const endpoint=f(13401,2).pow(3);
ok(endpoint.eq(f(2406642720201n,8))&&endpoint.lt(f(CHECKED)));
console.log("all exact margin checks passed:",records);
console.log("lower left",String(lhs),"upper right",String(rhs),"gap",String(gap));
console.log("q strict endpoint",String(endpoint),"covered through",String(CHECKED));
