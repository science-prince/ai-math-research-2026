
"use strict";
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
function rat(n,d=1){n=BigInt(n);d=BigInt(d);let g=gcd(n,d);return [n/g,d/g];}
const sum=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const sub=(a,b)=>sum(a,[-b[0],b[1]]);
const mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
const lt=(a,b)=>a[0]*b[1]<a[1]*b[0];
const x=rat(889,50);
let term=rat(1),p=term;
for(let j=1;j<=60;j++){term=div(mul(term,x),rat(j));p=sum(p,term);}
const remainder=div(div(mul(term,x),rat(61)),sub(rat(1),div(x,rat(62))));
const target=rat(750n**3n,8);
if(!lt(sum(p,remainder),target))throw Error("gamma bound");
console.log("e^(889/50) strictly below 750^3/8; directed 60-term Taylor enclosure");
const gap=sub(mul(sub(mul(rat(3),x),rat(1,1000)),rat(750)),mul(rat(13300),rat(601,200)));
if(!lt(rat(0),gap))throw Error("m threshold");
console.log("strict m comparison margin "+gap[0]+"/"+gap[1]);
