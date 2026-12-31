// Reproduce with Node >=18: node audit-near.mjs
"use strict";
const check=(b,m)=>{if(!b)throw Error(m);};
function shadow(){
 let tests=0, survivors=0, rows=0;
 for(let d=4;d<=56;d++)for(let tau=0;3*tau+2<=d;tau++)for(let s=d-2*tau;s<=d;s++){
  rows++;
  for(let x=0;x<=d;x++)for(let y=0;y<=d;y++){
   tests++;
   const t=Math.max(1,s-x),u=Math.max(0,s-y);
   if(t>d-x||u>d-y||t*y>tau||u*x>tau)continue;
   survivors++;
   check(x===0&&y===0,"shadow row bounds");
  }
 }
 check(rows===survivors,"one survivor per parameter row");
 return {maxDegree:56,rows,tests,survivors};
}
function row4(){
 // Clean indices 2,3. Their shadow has exactly the in-block neighbors.
 // The unspecified dirty shadow is maximized, which can only conceal failures.
 const B=[0,1,4,5],C=[0,1,4,5],anchors=[[2,3],[3,2]];
 const has=(b,c)=>!((b===2||b===3)&&c>=4)&&!((c===2||c===3)&&b>=4);
 const can=([b,c],[b1,c1])=>has(b,c1)&&has(b1,c);
 let legalCells=0, budgetPassed=0, rejected=0;
 for(const b of B)for(const c of C)for(const b1 of B)for(const c1 of C){
  if(b===b1||c===c1||b===c&&b<2||b1===c1&&b1<2)continue;
  legalCells++;
  const extras=[[b,c],[b1,c1]];
  let bad=0;for(const a of anchors)for(const q of extras)if(!can(a,q))bad++;
  if(bad>1){rejected++;continue;}
  budgetPassed++;
  check(extras.every(([u,v])=>u<2&&v<2&&u!==v),"forced crosses");
 }
 check(budgetPassed===2,"two orders of the same crosses");
 return {legalCells,budgetPassed,rejected};
}
function* perm(a,k=0){
 if(k===a.length){yield a;return;}
 for(let j=k;j<a.length;j++){
  [a[j],a[k]]=[a[k],a[j]];
  yield* perm(a,k+1);
  [a[j],a[k]]=[a[k],a[j]];
 }
}
function cycles(p){
 let seen=new Uint8Array(p.length), ls=[];
 for(let i=0;i<p.length;i++)if(!seen[i]){
  let n=0,v=i;
  while(!seen[v]){seen[v]=1;n++;v=p[v];}
  ls.push(n);
 }
 return ls;
}
function latinArithmetic(n){
 let de=0,mx=0, inv=0, ex=0, refused=0;
 for(const p of perm([...Array(n).keys()]))if(p.every((v,i)=>v!==i)){
  de++;
  const ls=cycles(p),twos=ls.filter(k=>k===2).length;
  mx=Math.max(mx,twos);
  if(n%2){check(twos<=(n-3)/2,"odd derangement");continue;}
  const df=n/2-twos, inversions=p.reduce((s,v,i)=>s+p.slice(i+1).filter(w=>w<v).length,0);
  if(!df){inv++;check((inversions-n/2)%2===0,"involution sign");}
  else if(df<=2){ex++;check(df===2&&ls.filter(k=>k===4).length===1&&ls.every(k=>k===2||k===4)&&(inversions-n/2)%2!==0,"exceptional cycle sign");}
  else refused++;
 }
 return {n,de,mx,inv,ex,refused};
}
function signClasses(){
 let tests=0,allowed=0;
 for(let d=4;d<=128;d+=2)for(let p=0;p<=d;p++){
  tests++;
  const m=d-p;
  const badP=d%4===0?m:p-1,badM=d%4===0?p:m-1;
  if(p&&badP>1||m&&badM>1)continue;
  allowed++;
  check(d%4===0&&(p===0||p===d),"sign classes force compatibility");
 }
 return {tests,allowed};
}
console.log("general shadow counts",JSON.stringify(shadow()));
console.log("degree4 crossing",JSON.stringify(row4()));
for(const n of [2,3,4,5,6,7,8,9])console.log("relative permutations",JSON.stringify(latinArithmetic(n)));
console.log("sign-class counts",JSON.stringify(signClasses()));
