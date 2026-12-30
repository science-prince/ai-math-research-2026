"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto");
function check(label,m,r,rows){
 let P=rows.length,L=m+r-1,F=r*m+r*(r-1)/2,sumA=0,sumK=0,sumJ=0,varK=0,E=null,h=crypto.createHash("sha256");
 for(let n=0;n<P;n++){
  let {a,S}=rows[n],b=rows[(n+1)%P].a;
  let A=a.reduce((x,y)=>x+y,0),W=a.reduce((x,y,g)=>x+g*y,0),K=S.length,Z=S.reduce((x,y)=>x+y,0),J=Z-m*K-K*(K-1)/2;
  let An=b.reduce((x,y)=>x+y,0),Wn=b.reduce((x,y,g)=>x+g*y,0);
  assert.equal(new Set(S).size,K);assert(S.every(g=>g>=m));assert(J>=0);
  assert.equal(An,A+2*r-2*K);assert.equal(Wn,W+An-Z);
  let ep=0;for(let g=1;g<Math.max(a.length,L+1);g++)ep+=Math.abs((a[g]||0)-(g<=m?r:Math.max(0,L+1-g)));
  if(E===null)E=ep;else assert.equal(E,ep);
  sumA+=A;sumK+=K;sumJ+=J;varK+=(K-r)**2;h.update(JSON.stringify([a,S])+"\n");
 }
 let excess2=2*(sumA-P*F);
 assert.equal(sumK,r*P);assert.equal(excess2,varK+2*sumJ);assert((E===0)===(excess2===0));assert(excess2<=2*P*E);
 console.log(JSON.stringify({label,m,r,P,F,E,sumA,sumK,sumJ,varK,excess2,digest:h.digest("hex")}));
}
function sharp(k){
 let m=4*k,d=m+1,S=m+2,L=m+3,T=m+4,P=m*T/2,mod=(x,n)=>(x%n+n)%n;
 function dis(x){let r=mod(x,4),a=mod(x,2*T);return [mod(x,2*m)<m?m:-m,mod(x,2*m)<m?-m:m,mod(x,2)?-d:d,[S,S,-S,-S][r],[L,d,-d,-L][r],a<T?T:-T,(a<T?[-L,-L,-L,d]:[-d,L,L,L])[r],[-S,-S,S,S][r]];}
 let rows=[];for(let x=0;x<P;x++){
  let a=Array(T+1).fill(0);for(let g=1;g<=T;g++)for(let z of dis(x-g))if(z>=g)a[g]++;
  rows.push({a,S:dis(x).filter(d=>d<0).map(d=>-d)});
 }
 check("sharp-odd-k"+k,m,4,rows);
}
function constExample(m){
 let r=2,L=m+1,T=m+2,S=m+1,P=2*S,mod=(x,n)=>(x%n+n)%n;
 let dis=x=>[mod(x,2)?-m:m,mod(x,P)<S?S:-S,mod(x,P)<S?-S:S,mod(x,2)?T:-T];
 let rows=[];for(let x=0;x<P;x++){
  let a=Array(T+1).fill(0),lower=new Set(Array.from({length:2*m-1},(_,i)=>x-m+1+i)),ds=dis(x);
  for(let i=0;i<4;i++){let y=x+ds[i];assert.equal(y+dis(y)[i],x);assert(!lower.has(y));if(y>x)for(let z=x-T;z<y;z++)if(!lower.has(z))assert(z+dis(z)[i]<x);lower.add(y);}
  for(let g=1;g<=T;g++)for(let z of dis(x-g))if(z>=g)a[g]++;
  for(let i=0;i<4;i++){let c=0;for(let g=1;g<=T;g++)if(dis(x-g)[i]>=g)c++;assert.equal(c%2,x%2);}
  rows.push({a,S:ds.filter(d=>d<0).map(d=>-d)});
 }
 check("constant-birth-r2-m"+m,m,r,rows);
}
function genuine(k,lim){
 let m=4*k,t=2*m-1,Q=t+7,A=Array.from({length:Q+1},()=>new Set()),seen=new Map(),rs=[],bs=[],J=null;
 for(let n=3;n<lim;n++){
  let stop=Math.min(Q,n-1),used=new Set(),M=[],U=[];
  for(let a=1;a<=stop;a++)if(!used.has(a)){let b=Infinity;for(let z of A[a])if(z>a&&!used.has(z))b=Math.min(b,z);
   if(b===Infinity)U.push(a);else used.add(a),used.add(b),M.push([a,b]);}
  if(n>Q&&A.slice(1).every(s=>[...s].every(b=>b>Q))){
   let key=A.slice(1).map(s=>[...s].map(b=>n-b).sort((a,b)=>a-b).join(",")).join(";");
   if(seen.has(key)){
    J=seen.get(key);let P=n-J,ix=rs.length-P;assert(ix>=0);
    check("genuine-prefix-k"+k,1,Q/2,rs.slice(ix));check("genuine-block-k"+k,m,4,bs.slice(ix));return;
   }
   seen.set(key,n);let lo=0,hi=0,aFull=Array(Q+1).fill(0),aBlock=Array(Q+1).fill(0);
   for(let a=1;a<=Q;a++)for(let b of A[a]){let g=n-b;if(g>=aFull.length)aFull.length=g+1;aFull[g]=(aFull[g]||0)+1;if(a>=t){if(g>=aBlock.length)aBlock.length=g+1;aBlock[g]=(aBlock[g]||0)+1;}}
   aFull=Array.from(aFull,x=>x||0);aBlock=Array.from(aBlock,x=>x||0);
   rs.push({a:aFull,S:M.map(([a,b])=>n-b)});bs.push({a:aBlock,S:M.filter(([a])=>a>=t).map(([a,b])=>n-b)});
  }
  for(let [a,b]of M){assert(A[a].delete(b));if(b<=Q)assert(A[b].delete(a));}
  for(let a of U){A[a].add(n);if(n<=Q)A[n].add(a);}
 }
 throw Error("no literal return");
}
for(let k of [1,3,5,7,9,15,25])sharp(k);
for(let m of [1,5,9,13,25])constExample(m);
genuine(1,50000);genuine(2,200000);
