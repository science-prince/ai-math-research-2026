"use strict";
const assert=require("node:assert/strict");
const mod=(x,m)=>(x%m+m)%m;
const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
const bit=(x,j)=>(x>>j)&1;
function lift(next,prev,maxgap,per){
 const cyc=new Int16Array(per);cyc.fill(-1);const ht=new Int32Array(per),wind=[];
 for(let r=0;r<per;r++)if(cyc[r]<0){
  let id=wind.length,x=r,j=r;
  do{assert(cyc[j]<0);cyc[j]=id;ht[j]=Math.floor(x/per);let y=next(x);assert(y>x&&prev(y)===x);x=y;j=mod(x,per);}while(j!==r);
  assert((x-r)%per===0);wind.push((x-r)/per);
 }
 const offset=[];let total=0;for(let w of wind){offset.push(total);total+=w;}
 const identifier=x=>{let r=mod(x,per),i=cyc[r];return offset[i]+mod(Math.floor(x/per)-ht[r],wind[i]);};
 const map=new Int16Array(total);map.fill(-1);const reps=[];
 for(let x=-maxgap;x<0;x++)if(next(x)>=0){let id=identifier(x);assert(map[id]===-1);map[id]=reps.length;reps.push(x);}
 assert(reps.length===total);
 const lab=x=>{let i=map[identifier(x)];assert(i>=0);return i;};
 let ord=wind.reduce(lcm,1);
 return {lab,reps,ord,shift:reps.map(x=>lab(x+per))};
}
function activeSets(F,d,per,parity){const T=x=>F(x+d),Ti=x=>F(x)-d;
 let v=lift(T,Ti,2*d,per),n=v.reps.length;assert(n===d&&n<=15);
 let Q=per*v.ord,adj=new Uint16Array(n);
 for(let x=0;x<Q;x++){const j=v.lab(x),h=v.lab(F(x));assert(j!==h);adj[j]|=1<<h;adj[h]|=1<<j;}
 let sets=[];
 function rec(j,A,block,pc){if(j===n){if(pc%2===parity)sets.push(A);return;}rec(j+1,A,block,pc);if(!(block&(1<<j)))rec(j+1,A|(1<<j),block|adj[j],pc+1);}
 rec(0,0,0,0);
 return {v,Q,sets,adj};
}
function cross(H,maxgap){let c=0;for(let x=-maxgap;x<0;x++)if(H(x)>=0)c++;return c;}
function pop(A){let n=0;while(A){A&=A-1;n++;}return n;}
function periodic(fn,P){const d=new Int16Array(P);for(let i=0;i<P;i++)d[i]=fn(i)-i;return x=>x+d[mod(x,P)];}

const m=4,b=5,d=m+1,S=m+2,Q=2*m*d,W=2*m,A=24,B=2;
const f=x=>{let r=mod(x,W);return bit(b,r%m)^(r>=m?1:0);};
const F=x=>f(x)?x+m:x-m;
let {v,Q:P,sets}=activeSets(F,d,W,0);assert(P===Q&&sets.includes(A));
let O=x=>bit(A,v.lab(x)),N=periodic(x=>O(x)?F(x):x+d,Q),R=periodic(x=>O(x-d)?F(x):x-d,Q);
let q=lift(x=>N(N(x)),x=>R(R(x)),2*d,Q),partner=q.reps.map(x=>q.lab(N(x))),path=new Int8Array(q.reps.length),pn=0;
for(let i=0;i<path.length;i++)if(i<partner[i]){path[i]=pn+1;path[partner[i]]=-(pn+1);pn++;}
let H=x=>{let j=path[q.lab(x)];return (j>0)===!!bit(B,Math.abs(j)-1)?N(x):R(x);};
let E=x=>2*x-F(x),G=x=>O(x)?x+d:O(x-d)?x-d:F(x),F3=x=>H(x)===N(x)?R(x):N(x);
let crossingCounts=[cross(E,m),cross(G,d),cross(H,d)];assert(crossingCounts.every(x=>x%2===0));
let C=[0];for(let r=1;r<W;r++)C.push(C[r-1]+(f(r)?0:1));
const lam=x=>mod(Math.floor(x/W)-C[mod(x,W)],d);
let labels=[];for(let x=0;x<Q;x++)if(O(x)&&!labels.includes(lam(x)))labels.push(lam(x));labels.sort((a,b)=>a-b);
let Rnpn=0,Rnnn=0,c1=0,c2=0;
for(let r=0;r<W;r++)if(!f(r)&&!f(r+2)){if(f(r+1))Rnpn++;else Rnnn++;}
for(let j of labels){if(labels.includes(mod(j-1,d)))c1++;if(labels.includes(mod(j-2,d)))c2++;}
let D=x=>O(x)&&!f(x), M=0,forced1=[],forced2=[],odd=0;
for(let x=0;x<Q;x++){
 assert(F3(F3(x))===x);if((F3(x)>x)!==(F3(x+S)>x+S))M++;
 if(Math.abs(F3(x)-x)===d)odd++;
 if(D(x)){assert(F3(x)<x&&F3(x-m)>x-m);
 if(D(x+2*d)){assert((F3(x)>x)!==(F3(x+S)>x+S));forced1.push(mod(x,Q));}
 if(D(x+2)){assert((F3(x-m)>x-m)!==(F3(x-m+S)>x-m+S));forced2.push(mod(x-m,Q));}
 }
}
let bound=Rnpn*(labels.length+c1)+Rnnn*(c1+c2);
let forcedAlternations=0,cycleMarks=[];
for(let p=0;p<2;p++){let x=p,ms=[];do{let neg=D(x),pos=D(x+m);assert(!(neg&&pos));if(neg||pos)ms.push([x,neg?0:1]);x=mod(x+S,Q);}while(x!==p);
let cnt=ms.reduce((s,a,i)=>s+(a[1]!==ms[(i+1)%ms.length][1]?1:0),0);forcedAlternations+=cnt;cycleMarks.push({parity:p,cnt,ms});}
assert(forcedAlternations>=bound&&M>=forcedAlternations);
assert(bound===forced1.length+forced2.length);
assert(new Set(forced1.concat(forced2)).size===bound&&M>=bound);
console.log(JSON.stringify({m,b,word:Array.from({length:W},(_,i)=>f(i)?"+":"-").join(""),A2labels:labels,thirdOrbitOrientationCode:B,Q,crossingCounts,Rnpn,Rnnn,c1,c2,forced1,forced2,bound,forcedAlternations,cycleMarks,M,oddEndpoints:odd,oddEndpointLower:2*m*(d-2*labels.length)}));
