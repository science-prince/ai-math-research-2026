"use strict";
const fs=require("node:fs");
const assert=(x,m="exact check")=>{if(!x)throw Error(m)};
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function lcm(a,b){return a/gcd(a,b)*b}
function rat(a,b=1n){a=BigInt(a);b=BigInt(b);assert(b!==0n);if(b<0n){a=-a;b=-b};const g=gcd(a,b);return [a/g,b/g]}
function read(s){let [a,b="1"]=s.split("/");return rat(a,b)}
const A=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),
      N=x=>[-x[0],x[1]], D=(x,y)=>A(x,N(y)), M=(x,y)=>rat(x[0]*y[0],x[1]*y[1]),
      V=(x,y)=>rat(x[0]*y[1],x[1]*y[0]),
      LT=(x,y)=>x[0]*y[1]<y[0]*x[1],
      EQ=(x,y)=>x[0]===y[0]&&x[1]===y[1],
      mul=(a,x)=>M(rat(a),x),
      sm=x=>x.reduce(A,rat(0)),
      dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0n),
      prim=x=>{const g=x.reduce(gcd,0n);assert(g);return x.map(v=>v/g)};
function intRow(v){const l=v.map(x=>x[1]).reduce(lcm,1n);return prim(v.map(x=>x[0]*(l/x[1])))}
function cofactorMat(rows){
 const out=[];
 for(let j=0;j<5;j++){
  const cols=[...Array(5).keys()].filter(k=>k!==j);
  const a=rows.map(v=>cols.map(k=>v[k]));
  const b=a[1], c=a[2], d=a[3];
  const minor=(i,j,k)=>b[i]*(c[j]*d[k]-c[k]*d[j])-b[j]*(c[i]*d[k]-c[k]*d[i])+b[k]*(c[i]*d[j]-c[j]*d[i]);
  const determinant=a[0][0]*minor(1,2,3)-a[0][1]*minor(0,2,3)+a[0][2]*minor(0,1,3)-a[0][3]*minor(0,1,2);
  out.push(j%2?-determinant:determinant);
 }
 return out;
}
const norm=[
 [3,2,1,0],[2,4,2,0],[1,2,3,0],[0,0,0,4]
];
function rows(data,j){
 const low=read(data.lowerT),high=read(data.upperT),u=read(data.lensRhs),c=read(data.lensCoeff);
 const th=data.score.map(read),out=[];
 for(let i=0;i<4;i++)for(const e of [-1,1]){
  let a=[0,0,0,0].map((_,k)=>rat(k===i?e:0));
  a.push(e<0?(i===3?low:rat(0)):(i===3?N(high):rat(-1)));
  out.push(intRow(a));
 }
 out.push(intRow([th[0],th[1],th[2],rat(-1),th[3]].map(v=>j?N(v):v)));
 for(const x of data.cuts[j]){
  const p=x.map(a=>rat(a,data.tangentDenom));
  const qv=norm.map(r=>sm(r.map((c,i)=>mul(c,p[i]))));
  const grad=qv.map((v,i)=>A(V(v,rat(2)),mul(i<3?i+1:0,c)));
  const offset=N(A(u,V(sm(p.map((v,i)=>M(v,qv[i]))),rat(4))));
  out.push(intRow([...grad,offset]));
 }
 return out;
}
function enumVertices(H){
 const V=new Map(),l=H.length;let systems=0;
 for(let i=0;i<l;i++)for(let j=i+1;j<l;j++)for(let k=j+1;k<l;k++)for(let m=k+1;m<l;m++){
  systems++;
  let v=cofactorMat([H[i],H[j],H[k],H[m]]);
  if(v[4]===0n)continue;
  if(v[4]<0n)v=v.map(x=>-x);
  if(H.some(h=>dot(h,v)>0n))continue;
  v=prim(v);V.set(v.join(","),v);
 }
 return [systems,[...V.values()]];
}
function* perms(R){
 if(!R.length){yield [];return}
 for(let i=0;i<R.length;i++)for(const r of perms(R.filter((_,k)=>k!==i)))yield[R[i],...r];
}
function cart([a,b,c,t,w]){
 return [[3n*a+2n*b+c,-a+2n*b+c,-a-2n*b+c,-a-2n*b-3n*c,4n*t],4n*w];
}
function maxDiameter(V,j){
 const permutations=(j?[...perms([1,2,3])].map(p=>[0,...p]):[...perms([0,1,2,3])]).map(p=>[...p,4]);
 const W=V.map(cart);let num=0n,den=1n,checks=0;
 for(let i=0;i<W.length;i++)for(let l=i;l<W.length;l++){
  let [a,x]=W[i],[b,y]=W[l],dy2=(x*y)**2n;
  for(let p of permutations){
   const d=a.reduce((s,v,k)=>s+(v*y-b[p[k]]*x)**2n,0n);checks++;
   if(d*den>num*dy2){num=d;den=dy2;}
  }
 }
 return [checks,rat(num,den)];
}
function verify(data){
 const side=read(data.anchorLower),u=read(data.lensRhs),c=read(data.lensCoeff);
 assert(EQ(u,D(rat(1),M(rat(3,8),M(side,side)))));
 assert(!LT(M(side,side),mul(8,M(c,c))));
 assert(LT(u,M(read(data.upperT),read(data.upperT))));
 const delta=rat(1,1000), ell=rat(49,50), ep=M(rat(9,8),delta);
 assert(LT(rat(4,9),D(V(M(side,side),rat(2)),rat(3,200))));
 assert(!LT(u,D(M(A(rat(1),ep),A(rat(1),ep)),M(rat(3,8),M(ell,ell)))));
 assert(LT(rat(499,500),M(rat(999,1000),rat(999,1000))));
 const claimed=[
  rat(350591430276199783801n,351472805721664000000n),
  rat(550622319030400710524827516038417n,554028742284128850511878400000000n)
 ];
 for(let j=0;j<2;j++){
  const H=rows(data,j),[systems,V]=enumVertices(H),[checks,C]=maxDiameter(V,j);
  assert(V.length===(j?42:34));assert(EQ(C,claimed[j])&&LT(C,rat(499,500)));
  console.log({j,cutRows:H.length,systems,vertices:V.length,checks,squaredMaximum:C.join("/")});
 }
}
if(require.main===module)verify(JSON.parse(fs.readFileSync(process.argv[2]??0,"utf8")));
