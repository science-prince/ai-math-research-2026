#!/usr/bin/env node
"use strict";
// Independent signed fixed-point interval replay for the joint t=675 proof.
const assert=require("node:assert/strict"), S=10n**46n;
const fdiv=(a,b)=>{assert(b>0n);const q=a/b;return a<0n&&a%b!==0n?q-1n:q;};
const cdiv=(a,b)=>-fdiv(-a,b);
const mn=xs=>xs.reduce((a,b)=>a<b?a:b),mx=xs=>xs.reduce((a,b)=>a>b?a:b);
function rat(a,b=1n){return [fdiv(BigInt(a)*S,BigInt(b)),cdiv(BigInt(a)*S,BigInt(b))];}
function dec(s){
 const [a,b=""]=String(s).split("."), p=((a[0]==="-"?"-"+a.slice(1)+b:a+b)||"0");
 return rat(BigInt(p==="-"?"0":p),10n**BigInt(b.length));
}
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[1],-a[0]], sub=(a,b)=>add(a,neg(b));
const prod=(a,b)=>{const xs=a.flatMap(x=>b.map(y=>x*y));return [fdiv(mn(xs),S),cdiv(mx(xs),S)];};
function div(a,b){assert(b[0]>0n);return [mn(a.flatMap(x=>b.map(y=>fdiv(x*S,y)))),mx(a.flatMap(x=>b.map(y=>cdiv(x*S,y))))];}
const sq=a=>prod(a,a), divn=(a,n)=>div(a,rat(n)), times=(n,a)=>prod(rat(n),a);
const gt=(a,b)=>a[0]>b[1], lt=(a,b)=>gt(b,a), one=rat(1),zero=rat(0);
const su=xs=>xs.reduce(add,zero), pr=xs=>xs.reduce(prod,one), cmp=(k,v)=>{assert(v,k);checks.push(k);};
function exp(a){
 let val=one,term=one;
 for(let j=1;j<=110;j++){term=divn(prod(term,a),j);val=add(val,term);}
 const rem=div(divn(prod(term,a),111),sub(one,divn(a,112)));
 return [val[0],val[1]+rem[1]];
}
function logAt(y){
 const z=sub(one,y);
 let p=one,s=zero;
 for(let j=1;j<=256;j++){p=prod(p,z);s=add(s,divn(p,j));}
 const tail=div(divn(prod(p,z),257),y);
 return [-(s[1]+tail[1]),-s[0]];
}
const checks=[];
const T=675n,x=dec("6.514"),m=12600n,L=6n,K=10370n,R=44n;
const q=T**3n,rho=dec("12.9"),mu=dec(".515"),c=dec("7.909"),r=dec("6.625"),s=dec(".1146"),
 g=dec(".16902"),E=dec("3.005"),A=dec("3.018"),C=dec("5.58"),a=dec("7.902");
const Rp=add(r,div(one,x)),Sp=add(s,rat(L,m)),Q=divn(pr([Rp,Sp,c]),L),
 bArg=divn(prod(c,add(r,div(Sp,x))),2);
cmp("x0",lt(exp(x),rat(T)));cmp("log2",gt(exp(dec(".7")),rat(2)));
cmp("rho",lt(exp(dec("2.557")),rho));cmp("a",gt(exp(div(a,times(L,mu))),rho));
cmp("bArg",gt(exp(dec("3.269")),bArg));
for(const [n,u] of [[K,"9.25"],[L*K,"11.05"],[m,"10"]])cmp("log "+n,gt(exp(dec(u)),rat(n)));
cmp("log20",gt(exp(rat(3)),rat(20)));cmp("base log x",gt(exp(rat(2)),x)&&gt(x,rat(4)));
const t=[[135,218,269,309,344,374,402,428,452,475,496],[406,446,480,511,539,564,588,611,632,653,672],
 [676,702,725,748,769,790,809,828,846,863,880]];
const raw=[[102020,-240872,-523069,-771151,-994908,-1199637,-1388693,-1564399,-1728464,-1882205,-2026662],
 [918178,747604,593741,453411,324515,205553,95392,-6855,-101905,-190351,-272687],
 [2550494,2475981,2408506,2347417,2292180,2242352,2197554,2157464,2121799,2090311,2062782]];
const avgs=[];
for(let i=0;i<3;i++){
 const tau=rat(2*i+1,2), B=raw[i].map(j=>rat(j,10**6));
 for(let j=0;j<=10;j++){
   const u=rat(t[i][j],1000), z=rat(j,5);
   const f=add(prod(z,sub(logAt(u),one)),div(sq(add(prod(A,tau),div(z,u))),times(4,C)));
   cmp("tangent "+i+":"+j,lt(f,B[j]));
   if(j)cmp("monotone "+i+":"+j,lt(B[j],B[j-1]));
 }
 const integral=su(B.slice(1).map((b,j)=>divn(add(b,B[j]),20)));
 avgs.push(add(integral,divn(sub(B[0],B[10]),K)));
}
const row=divn(su(avgs),3),col=pr([C,Q,add(rat(1,3),rat(2,3n*(R-1n)))]),
 Acap=divn(pr([rho,E,c,add(r,div(Sp,x))]),T);
cmp("root log",lt(div(rat(3),sub(sub(one,rat(1,T)),rat(1,T*T))),E));
cmp("small lambda",5n*1000n<T**13n);
cmp("gamma norm",lt(pr([rat(17,16),rat(5,4),rat(5,4)]),rat(2))&&q>128n);
cmp("m0",gt(div(times(T,sub(times(9,x),dec("2.101"))),E),rat(m)));
cmp("K0",gt(div(times(m,x),c),rat(K)));cmp("R0",gt(prod(r,x),rat(R-1n)));
cmp("rank",gt(pr([r,s,c]),rat(L)));cmp("capacity",lt(Q,sq(times(L,g)))&&gt(Q,one));
cmp("rounding",lt(add(div(rat(L),c),div(rat(L,m),x)),one)&&lt(Rp,rat(7))&&lt(Sp,one));
cmp("scale",lt(pr([rat(35n*L,2),g]),rat(20))&&gt(sub(one,div(a,c)),divn(dec("6.7"),m))&&
 gt(prod(dec("1.54"),x),rat(10))&&lt(add(add(a,rat(3)),prod(dec("-3.16"),x)),zero));
cmp("A",lt(Acap,A));cmp("row",lt(row,dec(".463")));cmp("column",lt(col,dec("2.002")));
cmp("factorial",lt(divn(dec("9.75"),K),dec(".001")));
cmp("tiny",lt(add(divn(dec("22.10"),K),rat(2,L*K*K)),dec(".0022")));
cmp("q charge",lt(pr([rat(4n*L),g,c,Sp]),dec("3.692")));
const lhs=prod(sub(times(L,sub(one,divn(sq(sub(one,mu)),2))),one),dec("2.557"));
const rhs=su([".0022","4.77","3.692",".463","2.002"].map(dec));
cmp("terminal",gt(lhs,rhs));
const lanes=(q-26n)/24n+1n,last=25n+24n*(lanes-1n);
cmp("finite endpoint",last<q&&q<=last+24n);
function floor6(a){const d=10n**40n;assert.equal(fdiv(a[0],d),fdiv(a[1],d));return String(fdiv(a[0],d));}
console.log(JSON.stringify({checks:checks.length,tangents:33,monotonicity:30,source:"outward fixed-point 46d, independent 256-term direct log series",
 qcut:String(q),lanes:String(lanes),last:String(last),rowfloor6:floor6(row),colfloor6:floor6(col),Afloor6:floor6(Acap),
 lhsFloor6:floor6(lhs),rhsFloor6:floor6(rhs),marginFloor6:floor6(sub(lhs,rhs))}));
