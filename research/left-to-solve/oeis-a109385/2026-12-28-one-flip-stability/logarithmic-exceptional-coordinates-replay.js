'use strict';
const assert=require('node:assert/strict');
const fac=[1n];for(let n=1;n<=761;n++)fac[n]=fac[n-1]*BigInt(n);
const choose=(n,k)=>k<0||k>n?0n:fac[n]/(fac[k]*fac[n-k]);
const facW=(n,a,b,c)=>fac[n]/(fac[a]*fac[b]*fac[c]);
const R=n=>[Math.floor(n/3),Math.floor((n+1)/3),Math.floor((n+2)/3)];
const maxW=n=>facW(n,...R(n));
let seed=0x97425473;
const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
const sq=x=>x*x;
function geometry(k){
 const N=1<<k,full=N-1,pc=new Uint8Array(N),tri=new Uint32Array(N),Q=Array(3**k),edges=[];
 for(let x=0;x<N;x++){
  if(x){pc[x]=pc[x&(x-1)]+1;tri[x]=tri[x&(x-1)]+3**(31-Math.clz32(x&-x));}
  for(let j=0;j<k;j++)if(!(x&(1<<j)))edges.push([x,x|(1<<j),j]);
 }
 for(let u=0;u<N;u++)for(let d=full^u;;d=(d-1)&(full^u)){
  const v=u|d,id=tri[u]+2*tri[d],verts=[],parents=[];
  for(let s=d;;s=(s-1)&d){verts.push(u|s);if(!s)break;}
  for(let s=u;s;s&=s-1)parents.push(id+tri[s&-s]);
  for(let s=full^v;s;s&=s-1)parents.push(id+2*tri[s&-s]);
  Q[id]={u,v,verts,parents};if(!d)break;
 }
 return {N,full,pc,Q,edges};
}
function orientationExact(k,height){
 const {N,Q,edges}=geometry(k),G=new Map();
 for(let t=0;t<height**N;t++){
  let z=t,arr=new Uint8Array(N),sig=0,j=0,ok=true;
  for(let i=0;i<N;i++){arr[i]=z%height;z=Math.floor(z/height);}
  for(const [a,b] of edges){
   if(arr[a]===arr[b]){ok=false;break;}
   if(arr[a]<arr[b])sig|=1<<j;j++;
  }
  if(ok){if(!G.has(sig))G.set(sig,[]);G.get(sig).push(arr);}
 }
 let pairs=0,essential=0,vertices=0;
 for(const rows of G.values()){
  vertices+=rows.length;
  for(const L of rows)for(const H of rows){
   pairs++;
   const LQ=Q.map(q=>Math.max(...q.verts.map(i=>L[i]))),
      HQ=Q.map(q=>Math.min(...q.verts.map(i=>H[i])));
   if(!Q.every((q,id)=>q.parents.every(p=>LQ[p]!==LQ[id]||HQ[p]!==HQ[id])))continue;
   ++essential;
   for(let i=0;i<Q.length;i++){
     const q=Q[i],a=q.verts.filter(t=>L[t]===LQ[i]),b=q.verts.filter(t=>H[t]===HQ[i]);
     assert.equal(a.length,1);assert.equal(b.length,1);assert.equal(a[0]^b[0],q.u^q.v);
   }
   const dirs=Array.from({length:k},(_,j)=>Math.sign(L[1<<j]-L[0]));
   for(const [a,b,j] of edges){
    assert.equal(Math.sign(L[b]-L[a]),dirs[j]);assert.equal(Math.sign(H[b]-H[a]),dirs[j]);
   }
  }
 }
 console.log('orientation k='+k+' integerLevels='+height+' edgeStrictRows='+vertices+
     ' signatures='+G.size+' pairedCases='+pairs+' allEssential='+essential+' violations=0');
}
orientationExact(2,5);orientationExact(3,4);
let effectCases=0,faceTerms=0,effectEqual=0,minGap=Infinity;
for(let k=1;k<=7;k++){
 const {N,full,pc,Q,edges}=geometry(k),K=Q.length;
 const maps=new Map();
 let cases=0,equal=0,exactStrict=0;
 for(let it=0;it<132;it++){
  const n=600+3*k+it%3,m=n-k,[a0,b0,c0]=R(n);
  const la=[],lc=[];
  if(it>5){
   for(let t=0;t<(it%5)+1;t++)la.push([rng()&full,1+((rng()>>>24)%4)]);
   for(let t=0;t<(it%7)+1;t++)lc.push([rng()&full,1+((rng()>>>24)%4)]);
  }
  const A=Array.from({length:N},(_,v)=>a0+(it<6?(it>=3?3:0):0)+
     la.reduce((s,[q,c])=>s+((v&q)===q?c:0),0));
  const C=Array.from({length:N},(_,u)=>c0+
     lc.reduce((s,[q,c])=>s+((u&q)===u?c:0),0));
  for(const [u,v] of edges){assert(A[u]<=A[v]);assert(C[u]>=C[v]);}
  if(!maps.has(n))maps.set(n,new Map());const memo=maps.get(n);
  const w=(a,b,c)=>{const id=a*(m+1)+c;if(!memo.has(id))memo.set(id,facW(m,a,b,c));return memo.get(id);};
  let energy=0,ref=0,globalEnergy=0,specialEnergy=0,mixedA=0,mixedC=0,
    score=0n,ideal=0n;
  const s0=sq(3*a0-n)+sq(3*b0-n)+sq(3*c0-n);
  for(const {u,v} of Q){
   const z=k-pc[v],o=pc[u],d=k-z-o,a=A[v],c=C[u],b=n-a-c;
   const p=a-z,q=b-d,r=c-o;
   energy+=sq(3*p-m)+sq(3*q-m)+sq(3*r-m);
   ref+=sq(3*(a0-z)-m)+sq(3*(b0-d)-m)+sq(3*(c0-o)-m);
   globalEnergy+=sq(3*a-n)+sq(3*b-n)+sq(3*c-n);
   specialEnergy+=sq(3*z-k)+sq(3*d-k)+sq(3*o-k);
   mixedA+=(3*a-n)*(z-d);mixedC+=(3*c-n)*(o-d);
   score+=w(p,q,r);ideal+=w(a0-z,b0-d,c0-o);
  }
  let conditionalA=0,conditionalC=0;
  for(let x=0;x<N;x++){
   conditionalA+=(2**pc[x])*(3*A[x]-n)*(2*k-3*pc[x]);
   conditionalC+=(2**(k-pc[x]))*(3*C[x]-n)*(3*pc[x]-k);
  }
  assert.equal(2*mixedA,conditionalA);assert.equal(2*mixedC,conditionalC);
  assert(mixedA<=0&&mixedC<=0);
  assert.equal(energy,globalEnergy+specialEnergy-6*(mixedA+mixedC));
  assert.equal(ref,K*s0+specialEnergy);
  assert.equal(ideal,maxW(n));
  const id=A.every(a=>a===A[0])&&C.every(c=>c===C[0])&&
    Math.max(A[0],n-A[0]-C[0],C[0])-Math.min(A[0],n-A[0]-C[0],C[0])<=1;
  assert.equal(energy===ref,id);
  if(!id){assert(energy-ref>=18);minGap=Math.min(minGap,energy-ref);assert(score<ideal);exactStrict++;}
  else {assert.equal(score,ideal);equal++;}
  ++cases;faceTerms+=K;
 }
 effectCases+=cases;effectEqual+=equal;
 console.log('energy k='+k+' cases='+cases+' exactBalanced='+equal+' exactStrict='+exactStrict);
}
function fourCofactor(n){
 const k=2,m=n-k,{Q}=geometry(k),N=1<<n,full=N-1,pm=(1<<(m+1))-1,kx=4,
  band=Array.from({length:m+1},(_,i)=>Array.from({length:m+1},(_,j)=>j<i?0:Number(facW(m,i,j-i,m-j))));
 const expected=Number(maxW(n));
 const tab=Array.from({length:pm+1},(_,p)=>{
  const rr=[];for(let x=0;x<=m;x++)if((p>>>x)&1){let h=x;while(h<m&&((p>>>(h+1))&1))h++;
   rr.push([((1<<(h-x+1))-1)<<x,band[x][h]]);x=h;
  }return rr;
 });
 const table=Array(3**n),tc=new Uint32Array(N),pc=new Uint8Array(N);
 for(let x=1;x<N;x++){tc[x]=tc[x&(x-1)]+3**(31-Math.clz32(x&-x));pc[x]=pc[x&(x-1)]+1;}
 for(let u=0;u<N;u++)for(let d=full^u;;d=(d-1)&(full^u)){
  const id=tc[u]+2*tc[d],pa=[];let req=0;
  for(let x=d;;x=(x-1)&d){const y=u|x;req|=1<<((y&3)*(m+1)+pc[y>>>2]);if(!x)break;}
  for(let x=u;x;x&=x-1)pa.push(id+tc[x&-x]);
  for(let x=full^(u|d);x;x&=x-1)pa.push(id+2*tc[x&-x]);
  table[id]=[req,pa];if(!d)break;
 }
 function literal(code){
  let total=0;
  for(const [req,pa] of table)if((req&code)===req&&!pa.some(t=>(table[t][0]&code)===table[t][0]))++total;
  return total;
 }
 const Wfull=Array.from({length:n+1},(_,i)=>Array.from({length:n+1},(_,j)=>j<i?0:Number(facW(n,i,j-i,n-j))));
 const known=new Set();let base=-1;
 for(let s=0;s<1<<(n+1);s++){
  let num=0;for(let x=0;x<=n;x++)if((s>>x)&1){let h=x;while(h<n&&(s>>(h+1)&1))h++;num+=Wfull[x][h];x=h;}
  if(num<base)continue;if(num>base){base=num;known.clear();}
  for(let flip=0;flip<4;flip++){
   let id=0;
   for(let z=0;z<4;z++)for(let t=0;t<=m;t++)if(s>>(pc[z^flip]+t)&1)
    id|=1<<(z*(m+1)+t);
   known.add(id);
  }
 }
 assert(base>=expected);
 let best=-1,count=0,nonSigned=0,literalChecks=0,limit=1<<(kx*(m+1));
 const H=new Uint8Array(Q.length);
 for(let code=0;code<limit;code++){
  for(let t=0;t<Q.length;t++){
   let a=pm;for(const row of Q[t].verts)a&=(code>>>(row*(m+1)))&pm;H[t]=a;
  }
  let max=0;
  for(let i=0;i<Q.length;i++)for(const [mask,w] of tab[H[i]])
   if(!Q[i].parents.some(p=>(mask&H[p])===mask))max+=w;
  if(n<=5||(rng()>>>18)===0){assert.equal(max,literal(code));literalChecks++;}
  if(max>best){best=max;count=1;nonSigned=Number(!known.has(code));}
  else if(max===best){count++;nonSigned+=Number(!known.has(code));}
 }
 assert.equal(best,base);
 console.log('fourProfiles n='+n+' profiles='+limit+' literalChecks='+literalChecks+' optimum='+best+
   ' maximizers='+count+' outsideSignedSymmetric='+nonSigned);
}
for(let n=2;n<=6;n++)fourCofactor(n);
console.log('TOTAL energyCases='+effectCases+' exactTerms='+faceTerms+' balancedCases='+effectEqual+
 ' minimumScaledEnergyGap='+minGap+' violations=0');
