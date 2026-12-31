// Reproduce with Node >=18: node audit.mjs
"use strict";
const ck=(b,m)=>{if(!b)throw Error(m);};
const pairs=(a)=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
function listAudit(){
 const range=[0,1,2,3], base=[0,1], opt=[...base,2,3];
 let constant=0,full=0,hole=0;
 for(let state=0;state<81;state++){
  let z=state,m=range.map(()=>{let x=z%3;z=Math.floor(z/3);return x;});
  const L=m.map(x=>x===1?base:base.concat(x===0?2:3));
  const assign=(V,used=new Set())=>V.length===0||L[V[0]].some(c=>!used.has(c)&&assign(V.slice(1),new Set([...used,c])));
  const complete=assign(range);
  if(m.every(x=>x===m[0])){constant++;ck(!complete,"constant no SDR");continue;}
  if(m.includes(0)&&m.includes(2)){full++;ck(complete,"0+2 Hall");continue;}
  const v=m.indexOf(1), w=range.find(i=>m[i]!==1);ck(v>=0&&w!==undefined&&!complete,"mixed case");
  const vlist=range.filter(i=>i!==v),use=new Map([[w,m[w]===0?2:3]]);
  let k=0;for(const i of vlist)if(i!==w)use.set(i,k++);
  ck(assign(vlist)&&vlist.every(i=>L[i].includes(use.get(i))),"explicit hole assignment");
  const freq=[0,0,1,1,2,2];for(const c of use.values())freq[c]++;
  ck(freq.filter(x=>x===1).length===3&&freq[use.get(w)]===2&&freq[5]===2,"new singleton counts");
  hole++;
 }
 return {constant,full,hole};
}
function structure(T,n){
 const A=T.map((v,i)=>T.flatMap((w,j)=>j!==i&&v.some((z,k)=>z===w[k])?[j]:[]));
 const adj=(i,j)=>A[i].includes(j);
 ck(T.length===4*n&&A.every(a=>a.length===9),"nine regular");
 ck([0,1,2].every(i=>[...Array(n).keys()].every(j=>T.filter(v=>v[i]===j).length===4)),"four fibers");
 for(const [v,w] of pairs(T))ck(v.filter((x,i)=>x===w[i]).length<=1,"linear");
 let defining=0,intercalates=0, exteriorChecks=0;
 for(let v=0;v<T.length;v++)for(const [a,b] of pairs(A[v].filter(i=>i>v)))if(adj(a,b))for(const c of A[v])if(c>b&&adj(a,c)&&adj(b,c)){
  const C=[v,a,b,c];
  const counts=[0,1,2].map(j=>new Set(C.map(i=>T[i][j])).size);
  if(counts.includes(1))defining++;else {ck(counts.every(i=>i===2),"intercalate type");intercalates++;}
  for(let w=0;w<T.length;w++)if(!C.includes(w)){
   ck(C.filter(u=>adj(u,w)).length<=2,"external bound");exteriorChecks++;
  }
 }
 return {A,adj,defining,intercalates,exteriorChecks};
}
function checkFrozen(n,D,color){
 const T=Array.from({length:4*n},(_,i)=>[i>>2,((i>>2)+D[i%4])%n,((i>>2)+2*D[i%4])%n]);
 const {A,adj,defining,intercalates,exteriorChecks}=structure(T,n),C=[0,1,2,3];
 const z=[...color].map(v=>v==="-"?-1:+v);
 ck(z.length===T.length&&z.filter(x=>x<0).length===1&&z[0]===-1,"single hole");
 for(let i=0;i<T.length;i++)for(const j of A[i]){if(i&&j)ck(z[i]!==z[j],"proper hole coloring");ck((i%4)!==(j%4),"four-coloring by direction");}
 for(const i of C)for(let a=0;a<6;a++)ck(A[i].filter(j=>j>=4&&z[j]===a).length===(a>=3?2:0),"frozen slot counts");
 ck(intercalates===0&&defining===3*n,"no saturation");
 const B=[...new Set(A.slice(0,4).flat().filter(j=>j>=4))];
 let violation=null;
 for(let a=3;a<6;a++)for(let s=0;s<3;s++){
  const allowed=j=>j>=4&&(z[j]===a||z[j]===s);
  const seen=new Set();
  for(const b of B)if(z[b]===a&&!seen.has(b)){
   const Q=[b];seen.add(b);
   for(let u=0;u<Q.length;u++)for(const j of A[Q[u]])if(allowed(j)&&!seen.has(j)){seen.add(j);Q.push(j);}
   const m=C.map(i=>Q.filter(j=>z[j]===a&&adj(i,j)).length);
   if(!m.every(x=>x===m[0])&&!violation){
    const f=[...z];for(const j of Q)f[j]=z[j]===a?s:a;
    let hole;
    if(m.includes(0)&&m.includes(2)){
     f[m.indexOf(0)]=s;f[m.indexOf(2)]=a;
     const c=[0,1,2].filter(t=>t!==s);
     let k=0;for(const j of C)if(m[j]===1||j!==m.indexOf(0)&&j!==m.indexOf(2))f[j]=c[k++];
     hole=-1;
    }else{
     hole=m.indexOf(1);const w=m.findIndex(t=>t!==1);
     f[hole]=-1;f[w]=m[w]===0?s:a;
     const c=[0,1,2].filter(t=>t!==s);
     let k=0;for(const j of C)if(j!==w&&j!==hole)f[j]=c[k++];
    }
    ck(f.filter(t=>t<0).length===(hole<0?0:1)&&f.every(t=>t<6),"constructed assignment");
    for(let i=0;i<f.length;i++)for(const j of A[i])if(i!==hole&&j!==hole)ck(f[i]>=0&&f[i]!==f[j],"constructed coloring");
    let singleton=[];
    if(hole>=0){
     singleton=A[hole].filter(j=>A[hole].filter(k=>f[j]===f[k]).length===1);
     ck(singleton.length===3&&pairs(singleton).some(([u,v])=>!adj(u,v)),"no frozen block after swap");
    }
    violation={a,s,m,component:Q,hole,singleton};
   }
  }
 }
 ck(violation,"actual violation of universal frozen hypotheses");
 return {n,D,vertices:T.length,defining,intercalates,exteriorChecks,boundary:B.length,violation};
}
function reducedLatin(n){
 const t=Array.from({length:n},(_,i)=>[i]), row=Array.from({length:n},(_,i)=>1<<i), col=[(1<<n)-1];
 t[0]=Array.from({length:n},(_,i)=>i);
 for(let j=1;j<n;j++)col[j]=1<<j;
 let all=0,saturated=0,max=0;
 function at(i,j){
  if(i===n){
   all++;let c=0;
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)
    if(t[a][x]===t[b][y]&&t[a][y]===t[b][x]) c++;
   if(4*c===n*n*(n-1))saturated++;max=Math.max(max,c);return;
  }
  for(let v=0;v<n;v++){
   const b=1<<v;
   if((row[i]|col[j])&b)continue;
   t[i][j]=v;row[i]^=b;col[j]^=b;
   if(j===n-1)at(i+1,1);else at(i,j+1);
   row[i]^=b;col[j]^=b;
  }
 }
 at(1,1);
 return {n,all,saturated,max};
}
function saturatedModel(){
 const n=4,T=[...Array(16)].map((_,i)=>[i>>2,i%4,(i>>2)^(i%4)]);
 const s=structure(T,n), alpha=[0,2,3,1], color=T.map(([a,b])=>a^alpha[b]);
 for(let i=0;i<T.length;i++)for(const j of s.A[i])ck(color[i]!==color[j],"explicit four-color");
 ck(s.defining===12&&s.intercalates===12,"100% saturated");
 return {defining:s.defining,intercalates:s.intercalates,exteriorChecks:s.exteriorChecks,color:color.join("")};
}
console.log("slots",JSON.stringify(listAudit()));
console.log("frozen local",JSON.stringify(checkFrozen(31,[0,1,5,25],"-012415343502304431251232403015325030435341023540253540303250314235104212014523442351345102452315431502123454153012545020521")));
for(const n of [2,3,4,5,6])console.log("reduced Latin",JSON.stringify(reducedLatin(n)));
console.log("saturated four-coloring",JSON.stringify(saturatedModel()));
