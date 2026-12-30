"use strict";
const assert=require("node:assert/strict");
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a<0n?-a:a;}
function qr(n,d){const g=gcd(n,d);return [n/g,d/g];}
function add([a,b],[x,y]){return qr(a*y+b*x,b*y);}
function sub([a,b],[x,y]){return qr(a*y-b*x,b*y);}
function mul([a,b],[x,y]){return qr(a*x,b*y);}
function p(x){return x*x;}
let cases=0,entries=0;let ref=null;
function grid(R0,S0,m0,report){
 const R=BigInt(R0),S=BigInt(S0),m=BigInt(m0);
 assert(R>=44n&&1n<=S&&S<=m);
 const A=(R-1n)*m,B=S-1n,W=A+B;
 let full=0n,sel=0n,used=0;
 for(let r=0n;r<R;r++)for(let w=0n;w<S;w++){
   const z=m*(2n*r+1n-R)+(2n*w+1n-S);
   const q=p(z);full+=q;entries++;
   if(((3n*r+7n*w)%11n)<=6n){sel+=q;used++;}
 }
 const F=m*m*(R*R-1n)+(S*S-1n);
 assert.equal(3n*full,R*S*F);
 const split=m*m*(R-1n)*(2n*R-88n)+86n*(S-1n)*(S-2n)+B*(90n*A-84n*B);
 assert.equal(45n*p(W)-43n*F,split);
 assert(split>=0n&&sel<=full&&129n*sel<=45n*R*S*W*W);
 if(R===44n&&S===1n)assert.equal(129n*full,45n*R*S*W*W);
 cases++;
 if(report)ref={R:R0,S:S0,m:m0,full:full.toString(),selected:sel.toString(),used,cutFraction:qr(129n*sel,45n*R*S*W*W).map(String)};
}
for(const R of [44,45,47,58,71])for(let m=1;m<=29;m++)for(const S of new Set([1,Math.min(2,m),Math.max(1,Math.floor(m/2)),m]))grid(R,S,m,false);
grid(44,1450,12601,true);
const a=add([53n,8n],[500n,3257n]), b=add([573n,5000n],[1n,2100n]), q0=mul(mul(a,b),[7909n,6000n]);
const bound=mul(mul([279n,50n],q0),[45n,129n]);
const margin=sub([1001n,500n],bound);assert(margin[0]>0n);
console.log(JSON.stringify({cases,entries,identity:true,integerDecomposition:true,selectedBound:true,ref,transportBound:bound.map(String),strictGap:margin.map(String)}));

const qbar=[10284n,10000n];
const slackQ=sub(qbar,q0);
const slackEnd=sub([1001n,500n],mul(mul([279n,50n],qr(45n,129n)),qbar));
assert(slackQ[0]>0n&&slackEnd[0]>0n);
console.log(JSON.stringify({q0:q0.map(String),qbar:qbar.map(String),exactGeometryGap:slackQ.map(String),exactNormalGap:slackEnd.map(String)}));