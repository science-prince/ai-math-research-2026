// Independent mod-2 linear rank, direct weighted-tree shape grouping, and literal witnesses.
const dirs = weights => [...new Set(weights)].sort((a,b)=>a-b);
function sig(pos,neg){
 const c=Array(70).fill(0);pos.forEach(x=>c[x]++);neg.forEach(x=>c[x]--);
 return c.map((x,i)=>x?i+':'+x:'').filter(Boolean).join(',');
}
function rank(vectors){
 const basis=new Map();
 for(let a of vectors){
  while(a!==0n){const p=a&-a;
   if(!basis.has(p)){basis.set(p,a);break;}
   a^=basis.get(p);
  }
 }
 return basis.size;
}
function testRank(W){
 const vals=dirs(W), ids=[new Map(),new Map()], v0=[],v02=[];
 const inside=(a,b,c)=>vals.every(x=>[a,b,c].filter(y=>x===y).length<=W.filter(y=>x===y).length);
 const bit=(i,x)=>{if(!ids[i].has(x))ids[i].set(x,ids[i].size);return 1n<<BigInt(ids[i].get(x));}
 for(const a of vals)for(const b of vals)for(const c of vals){
  if(c<b||!inside(a,b,c))continue;
  const x=a+b+c;
  const q0=bit(0,sig([x],[a,b,c]))^bit(0,sig([a+b,a+c],[a,a,b,c]));
  const q2=bit(1,sig([x-2],[a,b,c]))^bit(1,sig([a+b-1,a+c-1],[a,a,b,c]));
  v0.push(q0);v02.push(q0^(q2<<256n)); // the palette yields fewer than 256 z^0 rows
 }
 if(ids[0].size>=256||rank(v02)!==v02.length)throw Error('rank witness failed');
 return [v0.length,rank(v0),rank(v02)];
}
const rankTotals={multisets:0,candidateColumns:0,oldDeficient:0,oldLostRank:0};
function enumerateRank(W,n,min){
 if(W.length===n){
  const [k,r,s]=testRank(W);
  rankTotals.multisets++;rankTotals.candidateColumns+=k;
  if(r<k){rankTotals.oldDeficient++;rankTotals.oldLostRank+=k-r;}
  return;
 }
 for(let a=min;a<=7;a++)enumerateRank([...W,a],n,a);
}
for(let n=3;n<=8;n++)enumerateRank([],n,2);
function prufer(P,n){
 const E=[];const freq=[...Array(n)].map(_=>1);
 for(const i of P)freq[i]++;
 for(const i of P){
  const j=freq.indexOf(1);
  E.push([i,j]);freq[i]--;freq[j]--;
 }
 E.push(freq.map((x,i)=>x===1?i:-1).filter(x=>x>=0));
 return E;
}
function canonical(W,E){
 function rooted(u,p){
  const subs=E.filter(e=>e.includes(u)).map(e=>e[0]===u?e[1]:e[0]).filter(x=>x!==p)
              .map(x=>rooted(x,u)).sort();
  return '{'+W[u]+':'+subs.join('')+'}';
 }
 return W.map((_,u)=>rooted(u,-1)).sort()[0];
}
function invariant(W,E) {
 let e={},z={};
 const N=W.map(()=>[]);
 for(const [i,j] of E){
  const k=[W[i],W[j]].sort((a,b)=>a-b).join(',');
  e[k]=1+(e[k]??0);N[i].push(j);N[j].push(i);
 }
 for(let i=0;i<W.length;i++)for(let j=0;j<N[i].length;j++)for(let k=j+1;k<N[i].length;k++){
  const x=W[i]+'|'+[W[N[i][j]],W[N[i][k]]].sort((a,b)=>a-b).join(',');
  z[x]=1+(z[x]??0);
 }
 return [e,z];
}
const sortRecord=ob=>Object.entries(ob).sort((a,b)=>a[0].localeCompare(b[0]));
function auditStar(W){
 const seen=new Map();let pass=0,all=0;
 const a=dirs(W).find(a=>W.filter(x=>x===a).length>1);
 function check(P){
  if(P.length===W.length-2) {
   const E=prufer(P,W.length),[B,C]=invariant(W,E);
   const e=B[[a,a].join(',')]??0;const w=C[a+'|'+[a,a].join(',')]??0;
   all++;
   if(w!==e*(e-1)/2)return;
   pass++;
   const k=JSON.stringify([sortRecord(B),sortRecord(C)]);
   const U=canonical(W,E);
   if(seen.has(k)&&seen.get(k)!==U)throw Error('invariant collides in proper star family');
   seen.set(k,U);
   return;
  }
  for(let i=0;i<W.length;i++)check([...P,i]);
 }
 check([]);
 return {W,all,pass,distinctSignatures:seen.size};
}
function unmarkedCoeffRows(W,E){
 const L=[new Map(),new Map(),new Map()];
 for(let j=-1;j<E.length;j++)for(let k=-1;k<E.length;k++){
  if(j<0&&k>=0||j>=0&&k>=0&&j>=k)continue;
  const P=[j,k].filter(i=>i>=0).map(i=>E[i]);
  const D=W.map((_,i)=>i);const go=x=>D[x]===x?x:go(D[x]);
  P.forEach(([a,b])=>D[go(a)]=go(b));
  const M=new Map(),S=new Map();
  W.forEach((w,u)=>{const i=go(u);M.set(i,(M.get(i)??0)+w);S.set(i,(S.get(i)??0)+1);});
  const part=[...M.values()].sort((a,b)=>a-b).join(',');
  L[P.length].set(part,(L[P.length].get(part)??0)+1);
 }
 return L.map(M=>[...M.entries()].sort());
}
function z2Coeff(W,E,want){
 let count=0;
 for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++){
  const U=W.map((_,i)=>i);const go=x=>U[x]===x?x:go(U[x]);
  [E[i],E[j]].forEach(([a,b])=>U[go(a)]=go(b));
  const D=new Map();
  W.forEach((w,u)=>{const p=go(u);const [a,b]=D.get(p)??[0,0];D.set(p,[a+w,b+1]);});
  const ds=[...D.values()];const w=ds.map(([h,j])=>h-j+1).sort((a,b)=>a-b).join(',');
  if(w===want)count++;
 }
 return count;
}
const W=[2,2,3,3,5], E1=[[0,2],[0,4],[1,2],[3,4]],E2=[[0,2],[0,3],[1,4],[2,4]];
const C1=unmarkedCoeffRows(W,E1),C2=unmarkedCoeffRows(W,E2);
if(JSON.stringify(C1)!==JSON.stringify(C2)||canonical(W,E1)===canonical(W,E2))throw Error('unmarked witness fails');
const q=[z2Coeff(W,E1,'3,4,6'),z2Coeff(W,E2,'3,4,6')];
if(q[0]===q[1])throw Error('marked separation fails');
const stars=[[2,2,3,4],[2,2,2,3,4],[2,2,3,4,5],[2,2,2,2,3,5],[2,2,2,3,5,7],[2,2,3,4,5,6]].map(auditStar);
const report={rankTotals,starEnumeration:stars,literalUnmarkedLinearAlgebra:{uniformLayerCounts:C1,markedCoordinate:'z^2 p_3 p_4 p_6',coefficientByTree:q}};
if(typeof console!=='undefined')console.log(JSON.stringify(report,null,2));
