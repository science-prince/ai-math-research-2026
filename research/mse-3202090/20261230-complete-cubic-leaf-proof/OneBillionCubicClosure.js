"use strict";
// Separate atanh logarithm enclosures, all numbers exact rational.
function gcd(a,b){a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a;}
class R{
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw Error("den");const a=gcd(n,d);this.n=n/a;this.d=d/a;}
 add(b){return new R(this.n*b.d+b.n*this.d,this.d*b.d);}
 sub(b){return new R(this.n*b.d-b.n*this.d,this.d*b.d);}
 mul(b){return new R(this.n*b.n,this.d*b.d);}
 div(b){return new R(this.n*b.d,this.d*b.n);}
 pow(n){n=BigInt(n);return new R(this.n**n,this.d**n);}
 lt(b){return this.n*b.d<b.n*this.d;}
 eq(b){return this.n===b.n&&this.d===b.d;}
 toString(){return this.d===1n?String(this.n):this.n+"/"+this.d;}
}
const f=(a,b)=>new R(a,b),one=f(1),two=f(2),T=1000n,Q=1000000000n;
function piece(v){
 const z=v.sub(one).div(v.add(one)),z2=z.pow(2);
 let t=z,a=f(0);
 for(let j=0;j<56;j++){a=a.add(t.div(f(2*j+1)));t=t.mul(z2);}
 const l=two.mul(a);
 return [l,l.add(two.mul(t).div(f(113)).div(one.sub(z2)))];
}
function log(v){
 let k=0;while(!v.lt(two)){v=v.div(two);k++;}
 if(v.lt(one))throw Error("log");
 const a=piece(v),b=piece(two);
 return [a[0].add(f(k).mul(b[0])),a[1].add(f(k).mul(b[1]))];
}
const lg=(v,y)=>y.lt(log(v)[0]),ll=(v,y)=>log(v)[1].lt(y);
const x0=f(69,10),m0=f(18600),rho=f(131,10),L=f(6),mu=f(209,250),c=f(323,25),
      r=f(603,100),s=f(7703,100000),g=f(1691,10000),rp=r.add(one.div(x0)),sp=s.add(L.div(m0)),
      w=f(1000002,1000000),u=one.add(f(1,3n*T*T));
let n=0;function ok(x){if(!x)throw Error("check "+n);n++;}
ok(lg(f(T),x0)&&lg(f(T**3n,8),f(466,25)));
ok(one.div(one.sub(f(1,T*T))).lt(w)&&w.div(f(T)).lt(f(1,999)));
ok(f(3).mul(w).div(one.sub(f(1,999))).lt(f(3004,1000)));
ok(u.add(f(1,T)).lt(two)&&u.lt(two));
ok(f(3).mul(u).div(one.sub(u.div(f(T**13n)))).lt(f(4))&&f(2,T**15n).lt(one)&&f(5,T**13n).lt(f(1,1000))&&f(5,T**12n).lt(f(14)));
ok(m0.lt(f(3).mul(f(466,25)).sub(f(1,1000)).mul(f(T)).div(f(3004,1000))));
ok(L.div(c).lt(r.mul(s))&&s.lt(one)&&rp.mul(sp).mul(c).div(L).lt(f(6).mul(g).pow(2)));
ok(f(9900).lt(m0.mul(x0).div(c))&&ll(f(9900),f(93,10))&&f(98,99000).lt(f(1,1000)));
ok(ll(c.mul(r.add(sp.div(x0))).div(two),f(3669,1000)));
ok(ll(f(12*9900),f(12))&&f(24,9900).lt(f(25,10000)));
ok(L.div(two).mul(rp).mul(f(5)).lt(f(93))&&f(93,T**12n).lt(one)&&lg(f(3),one)&&93*3<300&&ll(f(300),f(6))&&f(6).lt(x0));
const a=f(12905,1000);
ok(ll(rho,a.div(mu.mul(L)))&&a.lt(m0.mul(one.sub(a.div(c))).sub(f(3)).mul(x0)));
const sigma=two.mul(mu).sub(mu.pow(2));
const left=sigma.mul(L).sub(one).mul(f(2572,1000)),ell=f(3004,1000n*T);
const right=f(25,10000).add(f(517,100)).add(g.mul(L).mul(c).mul(
 rp.mul(rho).mul(ell).add(sp.mul(f(4).add(rho.mul(ell).div(x0))))
));
ok(lg(rho,f(2572,1000))&&right.lt(f(12419604,1000000))&&f(12419604,1000000).lt(left)&&left.eq(f(12444940928n,1000000000)));
ok(T**3n===Q&&Q<1000000001n);
console.log("all exact margin checks passed:",n);
console.log("left lower",String(left),"right upper",String(right),"gap",String(left.sub(right)));
console.log("strict base bound",String(T**3n),"portable interval upper exclusive",1000000001);
