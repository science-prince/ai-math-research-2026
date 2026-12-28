"use strict";
function pop(x){let s=0;while(x){x&=x-1;s++;}return s;}
function setup(n){
 const N=2**n,Q=3**n,raw=[];
 const bit=Array.from({length:N},(_,i)=>1n<<BigInt(i));
 for(let q=0;q<Q;q++){
  let x=q, A=0,B=0;const parent=[];
  for(let i=0;i<n;i++){
   const s=x%3;x=Math.floor(x/3);
   if(s===1)A|=1<<i;if(s!==0)B|=1<<i;
   if(s!==2)parent.push(q+(2-s)*3**i);
  }
  let mask=0n;const free=B^A;
  for(let S=free;;S=(S-1)&free){mask|=bit[A|S];if(!S)break;}
  raw.push({mask,parent,w:pop(free)});
 }
 function prime(f) {
  const is=raw.map(q=>(q.mask&f)===q.mask),P=[];
  for(let q=0;q<Q;q++)if(is[q]&&!raw[q].parent.some(p=>is[p]))P.push(q);
  return P;
 }
 function vertices(f){return Array.from({length:N},(_,i)=>i).filter(i=>!!(f&bit[i]));}
 function erase(f,D){for(const x of D)f&=~bit[x];return f;}
 function band(a,b){let f=0n;for(let x=0;x<N;x++)if(a<=pop(x)&&pop(x)<=b)f|=bit[x];return f;}
 return {n,N,Q,raw,prime,vertices,erase,band,bit};
}
let state=0x8a5e720f;
function rand(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0;}
let total=0, prNew=0,prLost=0,scoreEq=0,positiveSeparated=0,maxBlocks=0;
function check(S,f,D,tag=null){
 const old=S.prime(f),w=old.reduce((b,q)=>Math.max(b,S.raw[q].w),0);
 const r=Math.max(...D.map(i=>i.length));
 const chosen=new Set(D.flat());
 if(chosen.size!==D.flat().length||D.some(z=>z.some(x=>!(f&S.bit[x]))))throw Error("bad block");
 let dist=1000;for(let i=0;i<D.length;i++)for(let j=0;j<i;j++)for(const x of D[i])for(const y of D[j])dist=Math.min(dist,pop(x^y));
 if(!(dist>w+r))throw Error("bad spacing "+[S.n,w,r,dist]);
 const oldSet=new Set(old);
 const full=S.prime(S.erase(f,D.flat())),fullSet=new Set(full);
 const gone=old.filter(x=>!fullSet.has(x)),fresh=full.filter(x=>!oldSet.has(x));
 let d0=0, n0=new Set(),l0=new Set();
 for(const e of D){
  const p=S.prime(S.erase(f,e)),ps=new Set(p);d0+=p.length-old.length;
  for(const q of p)if(!oldSet.has(q)){if(n0.has(q))throw Error("new overlap");n0.add(q);}
  for(const q of old)if(!ps.has(q)){if(l0.has(q))throw Error("lost overlap");l0.add(q);}
 }
 if(n0.size!==fresh.length||fresh.some(q=>!n0.has(q)))throw Error("pooled new mismatch");
 if(l0.size!==gone.length||gone.some(q=>!l0.has(q)))throw Error("pooled lost mismatch");
 if(full.length-old.length!==d0)throw Error("score additivity");
 total++;scoreEq++;prNew+=fresh.length;prLost+=gone.length;maxBlocks=Math.max(maxBlocks,D.length);
 if(d0>0)positiveSeparated++;
 if(tag)console.log(tag,"N",S.n,"WIDTH",w,"BLOCKS",D.length,"MAX_BLOCK_SIZE",r,"MIN_DIST",dist,"OLD",old.length,"FINAL",full.length,"NEW",fresh.length,"LOST",gone.length);
}
for(const n of [6,7,8,9,10]){
 const S=setup(n),a=Math.floor(n/3),w=Math.floor(n/3),F=S.band(a,a+w);
 let x=2**Math.floor(n/2)-1,y=(S.N-1)^x;
 const around=v=>[v,...S.vertices(F).filter(z=>pop(z^v)===1).slice(0,2)];
 const D=n===6?[around(x).slice(0,2),[y]]:n===7?[around(x).slice(0,2),around(y).slice(0,2)]:[around(x),around(y)];
 check(S,F,D,"EXACT_BAND_BLOCK_FIXTURE");
}
for(let n=3;n<=7;n++){
 const S=setup(n);
 for(let z=0;z<96;z++){
  let F=0n;for(let x=0;x<S.N;x++)if(rand()%100<(z%3===0?30:z%3===1?50:75))F|=S.bit[x];
  const old=S.prime(F),w=old.reduce((b,q)=>Math.max(b,S.raw[q].w),0),
   V=S.vertices(F).map(x=>[x,rand()]).sort((a,b)=>a[1]-b[1]).map(x=>x[0]), D=[];
  for(const x of V)if(D.every(z=>pop(x^z[0])>w+1))D.push([x]);
  if(D.length>=2)check(S,F,D);
 }
}
console.log("TOTAL_EXACT_CASES",total,"SCORE_IDENTITIES",scoreEq,"CHECKED_POOLED_NEW",prNew,"CHECKED_POOLED_LOST",prLost,
 "POSITIVE_SEPARATE_SUM_CASES",positiveSeparated,"MAX_BLOCKS",maxBlocks);
