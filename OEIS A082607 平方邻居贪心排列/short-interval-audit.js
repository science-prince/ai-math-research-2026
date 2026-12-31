// Exact finite checks for the new short-interval arithmetic inequalities.
// This does not find an omission or verify any asymptotic hypothesis.
"use strict";
const ok=(v,s)=>{if(!v)throw Error(s);};
const isqrt=(n)=>{let z=Math.floor(Math.sqrt(n));while((z+1)**2<=n)z++;while(z*z>n)z--;return z;};
const bmax=45, totals={bands:0,rows:0,rootClasses:0,literalRootIterations:0,neighbors:0,pairBounds:0,maxCommon:0};
for(const X of [10000,65001,420013,3333331,10000019,100000003]){
 for(const [u,v] of [[1,1],[3,4],[1,2],[1,4],[1,8],[1,16],[1,32],[1,64]]){
  const rows=[];
  for(let b=1;b<=bmax&&36*v*v*b<=u*u*X;b++){
   const classes=[];for(let k=0;k<b;k++)if((k*k+1)%b===0)classes.push(k);
   if(!classes.length)continue;
   const lo=isqrt(b*X-1)+1, hi=isqrt(Math.floor(b*X*(v+u)/v)-1);
   const A=[],B=[];
   for(let x=lo;x<=hi;x++){
    totals.literalRootIterations++;
    if((x*x+1)%b===0)A.push((x*x+1)/b);
   }
   for(const k of classes){
    const r=lo+(k-lo%b+b)%b;let n=0;
    for(let x=r;x<=hi;x+=b){B.push((x*x+1)/b);n++;}
    ok(36*v*v*b*n*n>=u*u*X,"one-class short row bound");
    totals.rootClasses++;
   }
   B.sort((x,y)=>x-y);
   ok(A.length===B.length&&A.every((x,i)=>x===B[i]),"literal/root progression disagreement");
   rows.push([b,A]);totals.rows++;totals.neighbors+=A.length;
  }
  if(!rows.length)continue;
  totals.bands++;
  for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++){
   const [b,A]=rows[i],[c,B]=rows[j],S=new Set(A);
   const count=B.filter(x=>S.has(x)).length;
   ok(b*count*count<=9*c,"short-window intersection upper bound");
   totals.maxCommon=Math.max(totals.maxCommon,count);totals.pairBounds++;
  }
 }
}
console.log(JSON.stringify(totals));
console.log("All comparisons exact; neither an omitted center nor the asymptotic statement is asserted by this audit.");
