'use strict';
// Complete orbit generation, cyclic difference partitions and Algorithm X.
const P=41;
function check(x,msg){if(!x)throw new Error(msg)}
let maps={}; 
function reps(k,fn){
 function rec(g,left){
  if(g.length===k-1){
   g.push(left);
   for(let i=1;i<k;i++){
    let j=0;
    while(j<k&&g[j]===g[(j+i)%k])j++;
    if(j<k&&g[j]>g[(j+i)%k]){g.pop();return;}
   }
   let pts=[0];for(let i=0;i<k-1;i++) pts.push(pts[i]+g[i]);
   fn(pts);g.pop();return;
  }
  for(let a=1;a<=left-(k-1-g.length);a++){
   g.push(a);rec(g,left-a);g.pop();
  }
 }
 rec([],P);
}
function tkey(a,b,c){
 let x=b-a,y=c-b,z=P-c+a;
 return Math.min((x*P+y)*P+z,(y*P+z)*P+x,(z*P+x)*P+y);
}
function tris(A,f){
 for(let c=2;c<A.length;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++)if(f(tkey(A[a],A[b],A[c])))return true;
 return false;
}
function nkey(A){
 let low=Infinity;
 for(const a of A){
  let s=0;for(const b of A)s+=2**((b-a+P)%P);
  if(s<low) low=s;
 }
 return low;
}
function pkey(A,B){
 let best=null;
 for(let j=1;j<P;j++){
  let a=nkey(A.map(x=>(j*x)%P)),b=nkey(B.map(x=>(j*x)%P));
  if(a>b)[a,b]=[b,a];
  if(!best || (a<best[0] || (a===best[0]&&b<best[1])))best=[a,b];
 }
 return best.join();
}
function basepairs(){
 const masks=new Map(),s2=new Map();
 let total5=0,ok5=0,raw=0;
 reps(5,A=>{
  total5++;
  let M=0;
  for(let j=1;j<5;j++)for(let i=0;i<j;i++){
   const d=A[j]-A[i],s=1<<(Math.min(d,P-d)-1);
   if(M&s)return;
   M|=s;
  }
  ok5++;
  if(!masks.has(M))masks.set(M,[]);
  masks.get(M).push(A);
 });
 check(total5===18278,'5-orbit count '+total5);
 const MAX=(1<<20)-1;
 for(const [m,L] of masks){let n=MAX^m;if(m>=n||!masks.has(n))continue;
  for(const A of L)for(const B of masks.get(n)){
   raw++;
   const k=pkey(A,B);
   if(!s2.has(k))s2.set(k,[A,B]);
  }
 }
 console.log('41-cycle derived S(2,5,41) finite base data 5-orbits/valid/base-pairs/multiplier classes',total5,ok5,raw,s2.size,JSON.stringify([...s2.values()]));
 return [...s2.values()];
}
function instance(S){
 const ids=new Map(), forbidden=new Set();
 for(const A of S)tris(A,t=>{check(!forbidden.has(t),'pair pattern overlaps');forbidden.add(t)});
 check(forbidden.size===20,'fixed exclusion count');
 let tr=0;
 reps(3,A=>{const k=tkey(...A);tr++;if(!forbidden.has(k))ids.set(k,1+ids.size)});
 check(tr===260&&ids.size===240,'3-orbit count');
 let count6=0,doubled=0,overlap=0;const rows=[],blocks=[];
 reps(6,A=>{
  count6++;const cols=[];
  let early=tris(A,t=>{const j=ids.get(t);
   if(j===undefined){overlap++;return true}
   if(cols.includes(j)){doubled++;return true}
   cols.push(j);
   return false;
  });
  if(!early){check(cols.length===20,'row length');rows.push(cols);blocks.push(A);}
 });
 check(count6===109668,'6-orbit count '+count6);
 console.log('completion rows 6-orbits/rejected duplicate first/rejected fixed triple first/rows/items',count6,doubled,overlap,rows.length,ids.size);
 return {rows,blocks,items:ids.size};
}
function solve(I, cap=4000000){
 const {rows,items}=I,M=items+1,N=rows.reduce((a,b)=>a+b.length,M);
 const L=new Int32Array(N),R=L.slice(),U=L.slice(),D=L.slice(),C=L.slice(),id=L.slice(),S=new Int32Array(M);
 for(let i=0;i<M;i++){L[i]=(i+M-1)%M;R[i]=(i+1)%M;U[i]=D[i]=i;C[i]=i}
 let ix=M;
 for(let i=0;i<rows.length;i++){
  const a=ix,len=rows[i].length;
  for(const c of rows[i]){
   L[ix]=a+(ix-a+len-1)%len;R[ix]=a+(ix-a+1)%len;C[ix]=c;id[ix]=i;
   U[ix]=U[c];D[ix]=c;D[U[c]]=ix;U[c]=ix;S[c]++;ix++;
  }
 }
 function cover(c){
  R[L[c]]=R[c];L[R[c]]=L[c];
  for(let i=D[c];i!==c;i=D[i])for(let j=R[i];j!==i;j=R[j]){
   U[D[j]]=U[j];D[U[j]]=D[j];S[C[j]]--;
  }
 }
 function undo(c){
  for(let i=U[c];i!==c;i=U[i])for(let j=L[i];j!==i;j=L[j]){
   S[C[j]]++;U[D[j]]=j;D[U[j]]=j;
  }
  R[L[c]]=c;L[R[c]]=c;
 }
 let visits=0,deep=0;const depth=new Int32Array(13),sol=[];
 function dfs(h){
  if(++visits>cap)return 'capped';
  depth[h]++;deep=Math.max(deep,h);
  if(!R[0])return 'found';
  let best=R[0];
  for(let c=R[0];c;c=R[c])if(S[c]<S[best]){best=c;if(!S[best])break;}
  if(!S[best])return;
  cover(best);
  for(let i=D[best];i!==best;i=D[i]){
   sol[h]=id[i];for(let j=R[i];j!==i;j=R[j])cover(C[j]);
   const ans=dfs(h+1);
   for(let j=L[i];j!==i;j=L[j])undo(C[j]);
   if(ans){undo(best);return ans;}
  }
  undo(best);
 }
 const res=dfs(0)||'none';
 if(res==='found'){let seen=new Set(sol.flatMap(i=>rows[i]));check(seen.size===items,'solution covers all');}
 return {res,visits,deep,depth:[...depth],solution:res==='found'?sol.map(i=>I.blocks[i]):null};
}
const B=basepairs();
for(const S of B){const I=instance(S), ans=solve(I);console.log('exact cover answer',JSON.stringify(ans));}

