// Node >=18; independent exact finite audits for the paper. No dependencies.
"use strict";
const ok=(v,m)=>{if(!v)throw Error(m);};
const OUT=[4,8,34,65,3,26,21]; // LA, LB, YA, YB, Z, UB, UA
const A=(i,j)=>Boolean(OUT[i]>>j&1);
const A28=(i,j)=>i-j===1||j-i>=3;
const oA=[6,2,5,4,1,3,0],oB=[5,3,6,4,0,2,1];
const p28=[[0,3,2,1,6,5,4],[2,1,0,5,4,3,6]];
const seq=(n)=>Array.from({length:n},(_,i)=>i);
function permutations(list, cb, p=[]){
 if(!list.length){cb(p);return;}
 for(const i of list)permutations(list.filter(j=>j!==i),cb,[...p,i]);
}
function optim(w,A){
 let min=Infinity,best=[],freq={};
 permutations(seq(w.length),p=>{
   let b=0;
   for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++)if(A(p[j],p[i]))b+=w[p[j]]*w[p[i]];
   freq[b]=(freq[b]||0)+1;
   if(b<min){min=b;best=[p];}else if(b===min)best.push(p);
 });
 return {min,best,freq};
}
function fold(w,A,stage){
 const V=w.flatMap((m,i)=>seq(m).map(r=>({i,r})));
 const adj=(u,v)=>V[u].i===V[v].i?V[u].r<V[v].r:A(V[u].i,V[v].i);
 function order(P){return P.flatMap(i=>seq(V.length).filter(v=>V[v].i===i));}
 let M=0,D=0,R=0,arcs=0,diag=null;
 for(let u=0;u<V.length;u++)for(let v=u+1;v<V.length;v++){
   const ab=adj(u,v),ba=adj(v,u);
   ok(!(ab&&ba),"no digon");
   const U=seq(V.length).filter(x=>adj(u,x)&&adj(x,v));
   const W=seq(V.length).filter(x=>adj(v,x)&&adj(x,u));
   if(ab||ba){
     arcs++;
     ok((ab?W:U).length===0,"no directed triangles");
     ok(seq(V.length).some(x=>(adj(u,x)||adj(x,u))&&(adj(v,x)||adj(x,v))),"underlying common neighbor");
   }else{
     M++;D+=Number(U.length>0)+Number(W.length>0);
     if(U.length)R+=W.length;if(W.length)R+=U.length;
     if(U.length>=2&&W.length>=2&&diag===null)diag=[u,v,U,W];
   }
 }
 function Wlist(P){
   const O=order(P),inv=new Map(O.map((v,i)=>[v,i])),E=[];
   for(let i=0;i<O.length;i++)for(let j=i+1;j<O.length;j++)if(adj(O[j],O[i]))E.push([O[j],O[i]]);
   const sets=E.map(([v,u])=>{
     // Enumerate all actual nonedges; independently apply the two official witness conditions.
     const L=[];
     for(let i=0;i<O.length;i++)for(let j=i+1;j<O.length;j++){
       const x=O[i],y=O[j];
       if(adj(x,y)||adj(y,x))continue;
       if((x===u&&j<inv.get(v)&&adj(y,v))||(y===v&&inv.get(u)<i&&adj(u,x)))L.push(x*O.length+y);
     }
     return L;
   });
   return {O,E,sets};
 }
 return {V,order,stage,adj,M,D,R,arcs,diag,Wlist};
}
function gcd(a,b){return b?gcd(b,a%b):a;}
function match(Q,P,filter=()=>true){
 const {O,E,sets}=Q.Wlist(P),n=O.length;
 const W=sets.map((z,i)=>z.filter(p=>filter(E[i],p,Q)));
 const degrees=new Map();for(const w of W)for(const p of w)degrees.set(p,(degrees.get(p)||0)+1);
 let den=1n;for(const e of degrees.values())den=den*BigInt(e)/gcd(den,BigInt(e));
 const loads=W.map(w=>w.reduce((s,p)=>s+den/BigInt(degrees.get(p)),0n));
 ok(loads.every(s=>s>=2n*den),"every backward arc has fractional load >=2");
 const matched=new Map();
 function aug(t,seen){
   for(const p of W[t>>1])if(!seen.has(p)){
     seen.add(p);if(!matched.has(p)||aug(matched.get(p),seen)){matched.set(p,t);return true;}
   }
   return false;
 }
 for(let t=0;t<2*W.length;t++)ok(aug(t,new Set()),"two distinct Hall assignments per arc");
 const U=E.map(()=>[]);
 for(const [p,t] of matched)U[t>>1].push([Math.floor(p/n),p%n]);
 const ids=U.flat().map(([u,v])=>u*n+v);
 ok(matched.size===2*E.length&&U.every((u,i)=>u.length===2&&u.every(([x,y])=>sets[i].includes(x*n+y)))
     &&new Set(ids).size===ids.length,"all exact witness memberships distinct");
 const s=loads.reduce((m,a)=>a<m?a:m,loads[0]),g=gcd(s,den);
 return {n,beta:E.length,minW:Math.min(...W.map(x=>x.length)),resourceCount:degrees.size,
   minLoad:[String(s/g),String(den/g)],matching:U.length*2,O,E,U};
}
function cut(w,A){
 const n=w.length,B=w.map(BigInt),mins=[],byD=[];
 for(let S=1;S<(1<<n)-1;S++){
  let r=0n,pass=0;
  for(let i=0;i<n;i++)if(S>>i&1){
   pass++;
   for(let j=0;j<n;j++)if(!(S>>j&1)){
    if(A(i,j))r+=2n*B[i]*B[j];
    else if(!A(j,i))r-=B[i]*B[j];
   }
  }
  byD.push(r);if(mins[pass-1]===undefined||r<mins[pass-1])mins[pass-1]=r;
 }
 return {mins:mins.map(String),strict:byD.every(x=>x>0n)};
}
const normal=[];
for(const m of [1,2,3,4])for(const n of [1,2,3,4])for(const b of [1,2,3,5]){
 const w=[m,n,b,b,2,n,m],v=optim(w,A);
 const target=m<n?[oA]:m>n?[oB]:[oA,oB];
 ok(v.min===2*Math.min(m,n)*b&&JSON.stringify(v.best.sort())===JSON.stringify(target.sort()),"symmetric split optimum");
 normal.push(w);
}
for(const w of [[2,3,5,5,1,1,4],[3,1,2,2,3,3,1],[1,2,7,7,1,4,5],[4,1,1,1,4,5,2],[1,1,2,2,1,4,4]]){
 const v=optim(w,A),ma=w[0]+w[6],mb=w[1]+w[5],target=ma<mb?[oA]:ma>mb?[oB]:[oA,oB];
 ok(v.min===Math.min(ma,mb)*w[2]&&JSON.stringify(v.best.sort())===JSON.stringify(target.sort()),"asymmetric split optimum");
 normal.push(w);
}
let matchedArcs=0,orderChecks=0;
const classic=[];
for(const w of normal){
 const Q=fold(w,A,"five-clique"),ma=w[0]+w[6],mb=w[1]+w[5];
 const orders=ma<mb?[oA]:ma>mb?[oB]:[oA,oB];
 for(const P of orders){
   const g=match(Q,P,(_,p,Q)=>Q.V[Math.floor(p/Q.V.length)].i!==4&&Q.V[p%Q.V.length].i!==4);
   ok(g.beta===Math.min(ma,mb)*w[2],"lifted optimum");
   orderChecks++;matchedArcs+=g.matching;
   if(JSON.stringify(w)==="[3,3,5,5,2,3,3]")classic.push({d:Q.D,r:Q.R,g:Q.M,diag:Q.diag,cut:cut(w,A),...g});
 }
}
const unequal=[];
for(const t of [16n,17n,32n,100n,10000n]){
 const a=t*t,w=[a-1n,a+1n,2n*a-4n*t,2n*a-4n*t,8n*t,a+1n,a-1n],z=cut(w,A);
 ok(z.strict,"new unequal strict cut");
 unequal.push({t:String(t),w:w.map(String),mins:z.mins});
}
const ww=[2,4,5,6,5,4,2],oo=optim(ww,A28),Q=fold(ww,A28,"28-vertex");
ok(oo.min===38&&JSON.stringify(oo.best)===JSON.stringify(p28),"exactly two quotient optima");
ok(seq(7).every(v=>JSON.stringify(p28[0].filter(x=>x!==v))!==JSON.stringify(p28[1].filter(x=>x!==v))),"optima not connected by moving one label");
const d28=p28.map(p=>match(Q,p));
ok(Q.M===93&&Q.D===186&&Q.R===1126&&Q.arcs===285&&Boolean(Q.diag),"28-vertex exact assumptions");
ok(d28.every(d=>d.beta===38&&d.matching===76&&String(d.minLoad)==="59,28"),"28-vertex exact H2 matching");
const cc=cut(ww,A28);
ok(cc.strict&&String(cc.mins)==="6,1,3,3,1,6","28-vertex strict mask minima");
console.log("classic",JSON.stringify(classic.map(({O,E,U,...x})=>x)));
console.log("new unequal",JSON.stringify(unequal));
console.log("symmetry/optimal-order totals",JSON.stringify({weightVectors:normal.length,quotientOrders:5040*(normal.length+1),orderChecks,matchedArcs}));
console.log("28 vertex",JSON.stringify({arcs:Q.arcs,gamma:Q.M,D:Q.D,R:Q.R,diag:Q.diag,cut:cc,quotient:oo,d28:d28.map(({O,E,U,...x})=>x)}));
console.log("CERTIFICATE28",JSON.stringify(d28[0],null,0));
