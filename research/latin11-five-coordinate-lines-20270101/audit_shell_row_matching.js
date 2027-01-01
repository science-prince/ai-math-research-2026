#!/usr/bin/env node
'use strict';
// Independent Latin trade enumeration: direct perfect matchings on prescribed
// moved column subsets, largest-row/minimum-degree anchor, literal witnesses.
const A=require('node:assert/strict'), p=11,F=(1<<p)-1,L=[...Array(p).keys()],P=Uint8Array.from({length:F+1},(_,x)=>x?1:0);
for(let m=1;m<=F;m++)P[m]=1+P[m&(m-1)];
const ind=b=>Math.clz32(b)^31, rot=(m,d)=>((m<<d)|(m>>(11-d)))&F;
const cache=new Map();
function reps(k){
 const out=[];
 function rec(a,start){
  if(a.length<k){for(let x=start;x<=p-(k-a.length);x++){a.push(x);rec(a,x+1);a.pop()}return}
  const m=a.reduce((s,x)=>s+(1<<x),0);
  for(let j=1;j<p;j++){
   const t=a.reduce((s,x)=>s|(1<<((x*j)%p)),0);
   for(const d of L)if(rot(t,d)<m)return;
  }
  out.push([m,a.slice()]);
 }
 rec([],0);return out.sort((a,b)=>a[0]-b[0]).map(x=>x[1]);
}
function row(X,i,mn,mx){
 const name=X.join('.')+':'+i+':'+mn+':'+mx;
 if(cache.has(name))return cache.get(name);
 const a=X[i], V=[], masks=new Map();
 const allowed=Array(11).fill(0), sources=Array.from({length:11},()=>new Int8Array(11).fill(-1));
 for(const c of L)for(const [h,b] of X.entries())if(h!==i){
  const d=(c+b-a+p)%p;allowed[c]|=1<<d;sources[c][d]=h;
 }
 for(let mask=F;mask>0;mask--)if(P[mask]>=mn&&P[mask]<=mx){
  const orig=Uint8Array.from({length:p},()=>1<<i), src=Array.from({length:p},(_,c)=>(a+c)%p);
  function match(U,T){
   if(!U){V.push([mask,rot(mask,a),P[mask],orig.slice(),src.slice()]);return}
   let select=-1,possible=0,amt=p+1;
   for(let j=U;j;){
    const c=ind(j&-j);j&=j-1;
    const C=allowed[c]&T, n=P[C];if(!n)return;
    if(n<amt){select=c;possible=C;amt=n;if(n===1)break}
   }
   while(possible){
    const q=possible&-possible,d=ind(q);
    possible^=q; orig[select]=1<<sources[select][d];src[select]=(a+d)%p;
    match(U^(1<<select),T^q);
   }
  }
  match(mask,mask);
 }
 const filter=(req)=>{if(!req)return V;if(!masks.has(req))masks.set(req,V.filter(v=>(v[0]&req)===req));return masks.get(req)};
 const ret={V,filter};cache.set(name,ret);return ret;
}
function all(X,m,cWant,sWant,mn){
 const r=X.length,mx=Math.min(cWant,m-(r-1)*mn),opts=X.map((_,i)=>row(X,i,mn,mx)), chosen=new Array(r), seen=new Uint8Array(p);
 let nodes=0, finals=0, affine=0, search=0, ans=null,fr={};
 const C=Uint8Array.from(L), M=Uint8Array.from(L);
 const minBegin=(m)=>{for(const d of L){const t=rot(m,d);if((t&1)&&t>m)return false}return (m&1)!==0};
 const G=L.map(r=>Uint8Array.from(L,c=>(r+c)%p)), W=new Uint8Array(p);
 const unique=new Set();
 function exact(U,V,rowMask){
  if(!rowMask)return true;
  let best=-1,opts=-1,n=12;
  for(let j=rowMask;j;){
    const row=ind(j&-j);j&=j-1;
    let q=0;
    for(let col=U;col;){const z=col&-col;col^=z;if(V&(1<<G[row][ind(z)]))q|=z}
    if(!q)return false;
    if(P[q]<n){best=row;n=P[q];opts=q;if(n===1)break}
  }
  while(opts){const b=opts&-opts,c=ind(b);opts^=b;
   W[best]=c;if(exact(U^b,V^(1<<G[best][c]),rowMask^(1<<best)))return true;
  }return false;
 }
 function finish(){
  finals++;
  for(const [i,a] of X.entries())G[a].set(chosen[i][4]);
  let dist=0,rm=0,cm=0,sm=0;
  for(const j of L){
   let R=0,K=0;
   for(const l of L){
    const v=G[j][l],s=(j+l)%p;
    R|=1<<v; K|=1<<G[l][j];
    if(v!==s){dist++;rm|=1<<j;cm|=1<<l;sm|=1<<s}
   }
   A.equal(R,F);A.equal(K,F);
  }
  A.equal(dist,m);A.equal(P[rm],r);A.equal(P[cm],cWant);A.equal(P[sm],sWant);
  const key=X.map(a=>Array.from(G[a]).join(',')).join(':'); A.ok(!unique.has(key));unique.add(key);
  let got=false;
  for(let d=9;d>=1&&!got;d--)for(const b of L){
   if(L.every(r=>{W[r]=(d*r+b)%p;return G[r][W[r]]===(r+W[r])%p})){got=true;break}
  }
  if(got)affine++;else{A.ok(exact(F,F,F),key);search++}
  let wC=0,wS=0;
  for(const j of L){wC|=1<<W[j];wS|=1<<G[j][W[j]]}
  A.equal(wC,F);A.equal(wS,F);
  const x=chosen.map(v=>v[2]).sort((a,b)=>a-b).join('');
  fr[x]=(fr[x]||0)+1;
  if(!ans)ans=[G.map(x=>Array.from(x)),Array.from(W)];
 }
 function sub(Q,d,CM,SM,anchor){
  nodes++;
  const rc=P[Q], cap=m-d;
  if(cap<rc*mn||cap>rc*mx||P[CM]>cWant||P[SM]>sWant)return;
  const CN=cWant-P[CM],SN=sWant-P[SM];
  let C1=0,S1=0;
  for(let j=0;j<11;j++){C1+=C[j]===1;S1+=M[j]===1}
  if(cap<C1+CN*2||cap<S1+SN*2)return;
  if(!Q){
    if(d===m&&P[CM]===cWant&&P[SM]===sWant)finish();
    return;
  }
  let rr=-1,fs=-1,wt=-1;
  for(let T=Q;T;){
    const bit=T&-T,j=ind(bit);T^=bit;
    let t=0;for(const c of L)if(seen[c]&bit)t|=1<<c;
    if(P[t]>wt){rr=j;fs=t;wt=P[t]}
  }
  const hi=cap-(rc-1)*mn;
  for(const v of opts[rr].filter(fs)){
    if(v[2]>hi||(v[2]===mn&&rr>anchor))continue;
    const u=CM|v[0],w=SM|v[1];
    if(P[u]>cWant||P[w]>sWant)continue;
    if(L.some(c=>seen[c]&v[3][c]))continue;
    mv(rr,v,Q,d,CM,SM,anchor);
  }
 }
 function mv(j,v,Q,d,CM,SM,a){
  chosen[j]=v;
  for(const c of L){seen[c]|=v[3][c];C[c]+=(v[0]>>c)&1;M[c]+=(v[1]>>c)&1}
  sub(Q^(1<<j),d+v[2],CM|v[0],SM|v[1],a);
  for(const c of L){seen[c]^=v[3][c];C[c]-=(v[0]>>c)&1;M[c]-=(v[1]>>c)&1}
 }
 // All positive-volume entries in the counts start at zero.
 C.fill(0); M.fill(0);
 for(const j of X.keys())for(const v of opts[j].filter(1)){
   if(v[2]!==mn||!minBegin(v[0]))continue;
   mv(j,v,(1<<r)-1,0,0,0,j);
 }
 return {nodes,finals,affine,search,ans,fr};
}
const m=Number(process.argv[2]??18),pick=process.argv[3]??'';
for(let r=6;r<=Math.floor(m/2);r++)for(let c=r;c<=Math.floor(m/2);c++)for(let s=c;s<=Math.floor(m/2);s++){
 const tuple=[r,c,s];
 if(r+c+s>m+2 || (pick&&pick!==tuple.join(',')))continue;
 const orbits=reps(r); A.equal(orbits.length,r===6?6:4);
 let count=0,nodes=0,af=0,sf=0,fr={},fst=null,facets=[];
 for(const [i,X] of orbits.entries())for(let mn=2;mn*r<=m;mn++){
   const z=all(X,m,c,s,mn);
   nodes+=z.nodes;count+=z.finals;af+=z.affine;sf+=z.search;
   for(const [x,v] of Object.entries(z.fr))fr[x]=(fr[x]||0)+v;
   facets.push([i,mn,z.finals,z.affine,z.search]);
   if(!fst&&z.ans)fst=z.ans;
 }
 A.equal(af+sf,count);
 console.log(JSON.stringify({m,tuple,count,nodes,af,sf,fr,facets,first:fst}));
}
