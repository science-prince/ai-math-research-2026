#!/usr/bin/env node
"use strict";
const crypto=require("node:crypto"), sort=x=>x.sort((a,b)=>a<b?-1:a>b?1:0), key=x=>x.join(",");
let memo=new Map(),upMemo=new Map();
function upper(x){
 const k=key(x);if(upMemo.has(k))return upMemo.get(k);
 let states=new Map([["",[]]]);
 for(let v of x){let next=new Map();for(let u of states.values()){
  let q=sort([...u,v]);next.set(key(q),q);
  for(let i=0;i<u.length;i++){if(i&&u[i]===u[i-1])continue;let q=[...u];q[i]*=v;sort(q);next.set(key(q),q);}
 }states=next;}upMemo.set(k,states);return states;
}
function mu(x){let k=key(x);if(memo.has(k))return memo.get(k);let s=1n;if(x.length>1){s=0n;for(let [z,y] of upper(x))if(z!==k)s-=mu(y);}memo.set(k,s);return s;}
const F=[0n,1n];for(let j=2;j<100;j++)F.push(F[j-1]+F[j-2]);
function gap(a,w,v){if(w>v)[w,v]=[v,w];let d=0;while(w<v){w*=a;d++;}return w===v?d:-1;}
function formula(d,s){let n=BigInt(s+1);if(d===0)n=s%2?F[(s-1)/2+3]-1n:2n*F[s/2+1]-1n;else if(d>0){let r=s-d-3;for(let j=0;j*2<=r;j++)n+=BigInt(r-2*j+1)*F[j+1];}return s%2?n:-n;}
function cases(){
 let C=new Map();function add(a,w,v,s){C.set(key([a,w,v,s]),[a,w,v,s]);}
 for(let a=2n;a<=8n;a++)for(let w=2n;w<=10n;w++)for(let v=w;v<=10n;v++)if(a!==w&&a!==v)for(let s=0;s<8;s++)add(a,w,v,s);
 for(let a of [2n,3n,4n,6n])for(let i=2n;i<=6n;i++)for(let j=i;j<=6n;j++)for(let s=0;s<12;s++)add(a,a**i,a**j,s);
 for(let [a,w] of [[4n,2n],[6n,2n],[8n,4n],[12n,6n],[9n,3n]])for(let d=0n;d<5n;d++)for(let s=0;s<12;s++)add(a,w,w*a**d,s);
 return [...C.values()].sort((x,y)=>{for(let j=0;j<4;j++)if(x[j]!==y[j])return x[j]<y[j]?-1:1;return 0;});
}
let rows=[],same=0,diff=0;
const assert=(x,k)=>{if(!x)throw Error(k);},digest=r=>crypto.createHash("sha256").update(r.join("\n")+"\n").digest("hex");
for(let [a,w,v,s] of cases()){
 let X=sort([w,v,...Array(s).fill(a)]),d=gap(a,w,v),m=mu(X),L=BigInt((s+2)*(s+1)/(w===v?2:1));
 assert(m===formula(d,s),key([a,w,v,s,m,d]));assert((m<0n?-m:m)*2n**BigInt(s+2)<=L*3n**BigInt(s+2),key(X));
 rows.push(key([a,w,v,s,d,m,upper(X).size]));if(d<0)diff++;else same++;memo.clear();upMemo.clear();
}
console.log(`cases=${rows.length} same=${same} different=${diff} digest=${digest(rows)}`);
function* parts(n,a=1){if(n===0){yield [];return;}for(let j=a;j<=n;j++)for(let tail of parts(n-j,j))yield [j,...tail];}
rows=[];
for(let n=4;n<=22;n++){
 let data=[...parts(n)].map(X=>[X,mu(X.map(i=>2n**BigInt(i)))]);
 const T=(u,v)=>data.reduce((s,[X,m])=>s+(X.length>=2&&X.at(-2)>=u&&X.at(-1)>=v?m:0n),0n);
 const B=(u,v)=>data.reduce((s,[X,m])=>s+(X.length>=3&&X.at(-3)>=2&&X.at(-2)>=u&&X.at(-1)>=v?m:0n),0n);
 const G=(u,v)=>B(u,v)-T(u,v);
 for(let u=2;u<=n;u++)for(let v=u;v<=n-u;v++){
  let a=Math.min(u+2,v),b=Math.max(u+2,v),c=u,e=v+2,j=Math.max(a,c),k=Math.max(b,e),g=G(u,v),t=T(u,v),f=B(u,v);
  assert(t-T(u,u+v)===-(n===u+v?1n:0n),key([n,u,v,"T"]));assert(g===G(a,b)+G(c,e)-G(j,k)+(n===u+v?1n:0n),key([n,u,v,"G"]));
  rows.push(key([n,u,v,t,f,g]));
 }
 memo.clear();upMemo.clear();
}
console.log(`threshold_cases=${rows.length} digest=${digest(rows)}`);
