'use strict';
// Literal and independent (no terminal core theorem in the direct checker).
function chk(x,msg='check') {if(!x) throw new Error(msg)}
function pop(x){let a=0;while(x){x&=x-1;a++}return a}
function rows(n,E,idx=-1){
 const A=new Uint16Array(n);
 for(let q=0;q<E.length;q++) if(idx===-1 || ((idx>>>q)&1)){
  const [i,j]=E[q]; A[i]|=1<<j; A[j]|=1<<i;
 }
 return A;
}
function rest(A,B){return A.map((a,i)=>a & ~B[i]);}
function OR(A,B){return A.map((a,i)=>a|B[i]);}
function isDeg(A,k){
 let I=(1<<A.length)-1;
 for(;;){
  let J=0;
  for(let i=0;i<A.length;i++)if(((I>>>i)&1)&&pop(A[i]&I)>k) J|=1<<i;
  if(J===0)return true;
  if(J===I)return false;
  I=J;
 }
}
function reach(A,s,t){
 let W=1<<s;
 for(;;) {
  const U=W;
  for(let i=0;i<A.length;i++) if((U>>>i)&1)W|=A[i];
  if((W>>>t)&1) return true;
  if(W===U) return false;
 }
}
function eachSubset(n,k,visit){
 if(k===0){visit(0);return}
 let x=(1<<k)-1;const L=(1<<n);
 while(x<L){
  if(visit(x))return true;
  const u=x&-x,v=x+u;
  x=v+(((v^x)/u)>>>2);
 }
 return false;
}
function validSets(n,E,k){
 const T=rows(n,E),ans=[];
 eachSubset(E.length,k,x=>{
  const R=rows(n,E,x);
  if(isDeg(R,1)&&isDeg(rest(T,R),2)) ans.push([R,rest(T,R)]);
  return false;
 });return ans;
}
function complete(V){
 const E=[];
 for(let j=0;j<V.length;j++)for(let i=0;i<j;i++)E.push([V[i],V[j]]);
 return E;
}
function unique(E){return new Set(E.map(([i,j])=>Math.min(i,j)+','+Math.max(i,j))).size===E.length;}
function verifyOre(){
 const L=complete([0,1,2,3,4,5]).slice(1);
 const A=validSets(11,L,5);
 chk(A.length>0,'A empty');
 let direct=0,bothForests=0,attempts=0; const counts=[];
 for(let a=1;a<=4;a++) {
  const V=[6,7,8,9,10]; const R=complete(V).concat(V.map((v,i)=>[i<a?0:1,v]));
  chk(unique(L.concat(R))&&L.length+R.length===29);
  const B=validSets(11,R,5);
  const thisCount=[a,A.length,B.length,0,0];
  for(const [f,d] of A)for(const [g,h] of B){
   if(reach(f,0,1)&&reach(g,0,1)){thisCount[3]++;bothForests++;continue}
   chk(isDeg(OR(f,g),1),'remaining forest');
   chk(!isDeg(OR(d,h),2),'bad: found decomposition');
   thisCount[4]++;direct++;
  }
  attempts+=A.length*B.length;counts.push(thisCount);
 }
 chk(direct>0 && bothForests>0 && attempts===direct+bothForests);
 console.log('all complementary ordinary K6 splits [split size,A valid,B valid,union forest-cycle,blue 3-core]:', JSON.stringify(counts));
 console.log('full candidate pairs',attempts,'rejected by red cycle',bothForests,'rejected by literal blue core',direct);
}
function exact(G,n){
 const A=rows(n,G);
 // Inputs connected; if a forest decomposition exists, its forest extends to a
 // spanning tree by moving additional edges from the other layer.
 if(G.length>3*n-4)return false;
 return eachSubset(G.length,n-1,i=>{
  const R=rows(n,G,i);
  return isDeg(R,1)&&isDeg(rest(A,R),2);
 });
}
let seed=10826;
function rng(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k;}
function shuffle(a){
 for(let i=a.length-1;i>0;i--){const j=rng(i+1);[a[i],a[j]]=[a[j],a[i]]}
 return a;
}
function satPair(n){
 const V=shuffle([...Array(n).keys()]),list=complete(V),d=[];
 for(let i=1;i<n;i++){
  const W=shuffle(V.slice(0,i)).slice(0,Math.min(2,i));
  for(const w of W)d.push([V[i],w]);
 }
 const keys=(a,b)=>Math.min(a,b)*n+Math.max(a,b);
 const K=new Set(d.map(e=>keys(...e)));
 const rest=shuffle(list.filter(e=>!K.has(keys(...e))));
 const C=V.map((_,i)=>i);
 function root(x){while(C[x]!==x)x=C[x];return x;}
 const f=[];
 for(const [a,b] of rest)if(root(a)!==root(b)){C[root(a)]=root(b);f.push([a,b]);}
 if(f.length!==n-1)return null;
 return [f,d];
}
function smallBoundary(extended){
 const outcomes={2:[0,0],3:[0,0]}; const findings=[];
 const total=extended?12000:640;
 for(let trial=0;trial<total;trial++){
  const n=extended?7+Math.floor((trial%12)/4):6+Math.floor((trial%8)/4),c=2+(trial%2);
  const Q=satPair(n);if(!Q)continue;
  const H=Q[0].concat(Q[1]); const v=rng(n),other=[];
  for(const [i,j] of H)if(i===v||j===v)other.push(i===v?j:i);
  if(other.length<c)continue;
  const dup=new Set(shuffle(other).slice(0,c));const G=[];
  for(const [i,j] of H){
   if(i!==v&&j!==v){G.push([i,j]);continue}
   const w=i===v?j:i;
   if(dup.has(w)){G.push([w,v]);G.push([w,n]);}
   else {G.push([w,rng(2)?v:n]);}
  }
  chk(unique(G)&&G.length===H.length+c);
  outcomes[c][0]++;
  if(!exact(G,n+1)){
   outcomes[c][1]++;
   if(!findings.some(x=>x.common===c)){ findings.push({common:c,n:n+1,v,w:n,G,F:Q[0],D:Q[1]});}
  }
 }
 console.log('exact experiments [tested, nondecomposable] with 2 or 3 duplicates:', JSON.stringify(outcomes));
 if(findings.length)console.log('first exact boundary failure each:',JSON.stringify(findings));
}
const ext=process.argv.includes('--extended');
if(!ext) verifyOre();
smallBoundary(ext);

