"use strict";
// Exact atanh-log bounds, independent of the factorial exponential replay.
function gc(a,b){a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a;}
class F{
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("den");const g=gc(n,d);this.n=n/g;this.d=d/g;}
 add(b){return new F(this.n*b.d+b.n*this.d,this.d*b.d);}
 sub(b){return new F(this.n*b.d-b.n*this.d,this.d*b.d);}
 mul(b){return new F(this.n*b.n,this.d*b.d);}
 div(b){return new F(this.n*b.d,this.d*b.n);}
 pow(k){return new F(this.n**BigInt(k),this.d**BigInt(k));}
 lt(b){return this.n*b.d<b.n*this.d;}
 toString(){return this.d===1n?String(this.n):this.n+"/"+this.d;}
}
const f=(a,b)=>new F(a,b),one=f(1),two=f(2);
function atanhLog(v){
 const d=v.sub(one).div(v.add(one)),e=d.pow(2);
 let a=d,s=f(0);
 for(let k=0;k<54;k++){s=s.add(a.div(f(2*k+1)));a=a.mul(e);}
 let lo=two.mul(s),hi=lo.add(two.mul(a).div(f(109)).div(one.sub(e)));
 return [lo,hi];
}
function log(v){
 let k=0;
 while(!v.lt(two)){v=v.div(two);k++;}
 if(v.lt(one))throw Error("log dom");
 const a=atanhLog(v),b=atanhLog(two);
 return [a[0].add(f(k).mul(b[0])),a[1].add(f(k).mul(b[1]))];
}
const ll=(v,a)=>log(v)[1].lt(a),lg=(v,a)=>a.lt(log(v)[0]);
const T=6000n,Q=238448270253n,w=f(1000001,1000000),u=one.add(f(1,3n*T*T));
let n=0;function ok(x){if(!x)throw Error("check "+n);n++;}
ok(lg(f(T),f(8))&&lg(f(T**3n,8),f(23)));
ok(one.div(one.sub(f(1,T*T))).lt(w)&&w.div(f(T)).lt(f(1,5900)));
ok(f(3).mul(w).div(one.sub(f(1,5900))).lt(f(3002,1000)));
ok(u.add(f(1,T)).lt(two)&&u.lt(two));
ok(f(3).mul(u).div(one.sub(u.div(f(T**13n)))).lt(f(4))&&f(2,T**15n).lt(one)&&f(5,T**13n).lt(f(1,1000)));
ok(f(5,T**12n).lt(f(14)));
ok(f(135000).lt(f(68999,1000).mul(f(T)).div(f(3002,1000))));
ok(f(20,61).lt(f(1,3))&&f(1,36).lt(one));
ok(135000>20*6444&&f(12).lt(f(97,8)));
ok(f(97,8).mul(f(5,179)).mul(f(61,20)).lt(f(51,50).pow(2)));
ok(f(97,8).mul(f(50)).lt(f(607))&&f(607,T**12n).lt(one)&&lg(f(3),one)&&607*3<2000);
ok(ll(f(2000),f(8))&&ll(f(20),f(3))&&f(60).lt(f(135000,61).sub(f(3)).mul(f(8))));
ok(f(17000).lt(f(135000*8,61))&&ll(f(17000),f(11))&&f(23,34000).lt(f(1,1000)));
ok(ll(f(61,2).mul(f(12).add(f(5,179*8))),f(5999,1000)));
ok(ll(f(40*17000),f(14))&&f(28,17000).lt(f(2,1000)));
const rhs=f(2,1000).add(f(75,10)).add(f(17*20*61,100).mul(
 f(97,8).mul(f(20)).mul(f(3002,1000n*T))
 .add(f(5,179).mul(f(4).add(f(20*3002,1000n*T*8n))))
));
const lhs=f(19).mul(f(299,100));
ok(rhs.lt(f(55847,1000))&&f(55847,1000).lt(lhs)&&lg(f(20),f(299,100)));
ok(T**3n===216000000000n&&T**3n<Q);
console.log("all exact margin checks passed:",n);
console.log("lower left",String(lhs),"upper right",String(rhs),"gap",String(lhs.sub(rhs)));
console.log("q strict endpoint",String(T**3n),"covered through",String(Q));
