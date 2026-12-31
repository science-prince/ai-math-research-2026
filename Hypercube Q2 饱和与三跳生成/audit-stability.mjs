// Reproduce with Node >=18: node audit-stability.mjs
"use strict";
const ck=(b,m)=>{if(!b)throw Error(m);};
const P=o=>new Map(Object.entries(o).map(([k,n])=>[k,BigInt(n)]));
function add(...ps){const o=new Map();for(const p of ps)for(const [k,n] of p)o.set(k,(o.get(k)??0n)+n);return new Map([...o].filter(([,n])=>n));}
const mul=(p,q)=>add(...[...p].flatMap(([ij,c])=>[...q].map(([kl,d])=>{const [i,j]=ij.split(",").map(Number),[k,l]=kl.split(",").map(Number);return new Map([[ [i+k,j+l].join(","),c*d ]]);})));
const sc=(c,p)=>mul(P({"0,0":c}),p);
const one=P({"0,0":1}),a=P({"1,0":1}),b=P({"0,1":1}),ab=mul(a,b),d=add(a,sc(-1,b));
const R4=sc(3,add(mul(d,d),mul(a,add(one,sc(-1,a),sc(-1,b)))));
const T2=mul(b,add(sc(2,one),sc(-2,a),sc(-3,b)));
ck(add(sc(4,a),sc(2,b),sc(-1,add(a,sc(11,ab),T2,R4))).size===0,"finite dual identity");
// Independent direct evaluation in a rational mesh, representing four times
// the residual by a numerator after putting a=i/D,b=j/D.
let mesh=0,low=0;const D=510n;
for(let i=0n;i<=D;i++)for(let j=0n;i+j<=D;j++){
 const R=3n*((i-j)*(i-j)+i*(D-i-j));
 ck(R===3n*(i*D-3n*i*j+j*j)&&R>=3n*(i-j)*(i-j),"quadratic nonnegative");
 if(4n*j<=D){low++;ck(4n*R>=3n*i*D,"low cutoff");}
 mesh++;
}
const abig=x=>x<0n?-x:x;
const gcd=(a,b)=>b?gcd(b,a%b):abig(a);
const Q=(n,d=1n)=>{if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return[n/g,d/g];};
const plus=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const neg=a=>[-a[0],a[1]], minus=(a,b)=>plus(a,neg(b));
const times=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const show=a=>a.join("/");
const E=Q(3n,400n),k=plus(Q(2n),times(Q(4n),E)),h=plus(Q(5n,2n),times(Q(2n),E));
const ul=minus(Q(1n),times(Q(8n,3n),E));
const hlo=plus(ul,times(Q(3n,2n),div(times(ul,ul),minus(k,ul))));
const rad=times(Q(16n,3n),times(h,E));
const gap=minus(hlo,k),g=minus(times(gap,gap),rad);
ck(eq(k,Q(203n,100n))&&eq(h,Q(503n,200n))&&eq(ul,Q(49n,50n)),"normalized inputs");
ck(eq(hlo,Q(294n,125n))&&eq(rad,Q(503n,5000n)),"bounds");
ck(gap[0]>0n&&eq(g,Q(771n,250000n)),"strict rational certificate");
// Independently verify the last comparison using all-integer cross products.
ck(294n*100n-203n*125n===4025n,"positive first gap");
ck(4025n**2n*5000n-503n*(125n*100n)**2n===2409375000n,"strict comparison after clearing denominators");
const c=Q(17n,80n),e=Q(1n,125n);
const k2=plus(Q(2n),times(Q(4n),e)),h2=plus(Q(5n,2n),times(Q(2n),e));
const u2=minus(Q(1n),div(times(Q(8n),times(c,e)),times(Q(3n),minus(Q(1n),times(Q(3n),c)))));
const lo2=plus(u2,times(Q(3n,2n),div(times(u2,u2),minus(k2,u2))));
const rad2=div(times(Q(4n,3n),times(h2,e)),c),sep=Q(191n,80n);
const gg=minus(sep,k2),low2=minus(lo2,sep),up2=minus(times(gg,gg),rad2);
ck(eq(k2,Q(254n,125n))&&eq(h2,Q(629n,250n))&&eq(u2,Q(10739n,10875n)),"optimized inputs");
ck(eq(lo2,Q(117989393n,49411650n))&&eq(rad2,Q(1184n,9375n)),"optimized bounds");
ck(eq(gg,Q(711n,2000n))&&eq(low2,Q(152629n,395293200n))&&eq(up2,Q(1043n,12000000n)),"optimized strict comparison");
console.log(JSON.stringify({optimizedC:show(c),epsilon:show(e),lower:show(lo2),radicand:show(rad2),lowerGap:show(low2),upperSquareGap:show(up2)}));
console.log(JSON.stringify({symbolicIdentity:true,mesh,low,k:show(k),h:show(h),u:show(ul),lower:show(hlo),radicand:show(rad),positiveGap:show(g)}));
