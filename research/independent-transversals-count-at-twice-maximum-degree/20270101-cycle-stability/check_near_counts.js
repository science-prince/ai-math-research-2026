"use strict";
const A=require("node:assert/strict");
let s=8217;
const rnd=n=>{s=(Math.imul(s,1664525)+1013904223)>>>0;return (s>>>8)%n};
const NS=[6,7,8,9,12,19,40,68,120,161,207,240];
function ekey(i,a,j,b){const u=4*i+a,v=4*j+b;return u<v?u+":"+v:v+":"+u;}
function dec(e){return e.split(":").map(x=>Number(x));}
function make(n,seed){
 const orig=new Set(),rem=new Set(),add=new Set();
 for(let i=0;i<n;i++)for(let a=0;a<2;a++)for(let b=2;b<4;b++)orig.add(ekey(i,a,(i+1)%n,b));
 let places = seed===0 ? [0,Math.floor(n/2)] : [...new Set(Array.from({length:seed%5},()=>rnd(n)))];
 const mouths=[];
 for(const i of places){rem.add(ekey(i,0,(i+1)%n,2));mouths.push(4*i,4*((i+1)%n)+2);}
 if(seed===0){
    const j=places[1];
    add.add(ekey(0,0,j,0));add.add(ekey(1,2,(j+1)%n,2));
 }else{
    for(let i=mouths.length-1;i>0;i--){const j=rnd(i+1);[mouths[i],mouths[j]]=[mouths[j],mouths[i]];}
    for(let k=0;k+1<mouths.length;k+=2){
       const [u,v]=[mouths[k],mouths[k+1]],i=Math.floor(u/4),j=Math.floor(v/4);
       const e=ekey(i,u%4,j,v%4);
       if(i!==j&&!orig.has(e)) add.add(e);
    }
    if(seed%3===1){const i=rnd(n);rem.add(ekey(i,1,(i+1)%n,3));}
    if(seed%9===8){const i=rnd(n);for(let a=0;a<2;a++)for(let b=2;b<4;b++)rem.add(ekey(i,a,(i+1)%n,b));}
 }
 return {orig,rem,add};
}
function trace(n,W,{orig,rem,add}){
 const ww=[1n,W-1n,1n,W-1n];
 const matrices=Array.from({length:n},(_,i)=>Array.from({length:4},(_,a)=>Array.from({length:4},(_,b)=>{
   const k=ekey(i,a,(i+1)%n,b);
   return !orig.has(k)||rem.has(k);
 })));
 const E=[...add].map(dec);
 let T=0n;
 let nIE=0;
 for(let mask=0;mask<2**E.length;mask++){
   const pin=Array(n).fill(-1);
   let sign=1n,ok=true;
   for(let i=0;i<E.length;i++)if(mask>>i&1){
       sign=-sign;for(const e of E[i]){const v=Math.floor(e/4),a=e%4;if(pin[v]>=0&&pin[v]!==a)ok=false;pin[v]=a;}
   }
   if(!ok)continue;
   nIE++;
   for(let st=0;st<4;st++){
      if(pin[0]>=0&&st!==pin[0])continue;
      let V=[0n,0n,0n,0n];V[st]=ww[st];
      for(let i=0;i<n-1;i++){
         const U=[0n,0n,0n,0n];
         for(let a=0;a<4;a++)if(V[a]>0n)for(let b=0;b<4;b++)
            if((pin[i+1]===-1||pin[i+1]===b)&&matrices[i][a][b]) U[b]+=V[a]*ww[b];
         V=U;
      }
      for(let a=0;a<4;a++)if(matrices[n-1][a][st])T+=sign*V[a];
   }
 }
 return [T,nIE];
}
let tests=0,subsets=0,withChord=0,outsideOld=0,witness="";
for(const n of NS)for(const W of [112n,224n,448n])for(let k=0;k<16;k++){
   const f=make(n,k);
   const nW=W**BigInt(n);
   const ww=[1n,W-1n,1n,W-1n];const Nv=Array(n).fill(0n);
   const extra=Array(4*n).fill(0n),deg=Array(4*n).fill(0n);
   const graph=[...[...f.orig].filter(e=>!f.rem.has(e)),...f.add];
   for(const e of graph){const [u,v]=dec(e);
     deg[u]+=ww[v%4];deg[v]+=ww[u%4];
     if(f.add.has(e)){extra[u]+=ww[v%4];extra[v]+=ww[u%4];}
   }
   A(deg.every(g=>g<=W));
   A(extra.every(g=>112n*g<=W));
   for(let i=0;i<n;i++)for(let a=0;a<2;a++)for(let b=2;b<4;b++)
       if(f.rem.has(ekey(i,a,(i+1)%n,b)))Nv[i]+=ww[a]*ww[b];
   const r=Nv.reduce((t,v)=>t+(v*112n<W*W?v:W*W/112n),0n);
   const [T,ss]=trace(n,W,f); subsets+=ss;
   A(T>=2n*nW);
   A(256n*W*W*(T-2n*nW)>=r*nW);
   tests++;
   const chord=[...f.add].some(e=>{const [u,v]=dec(e),i=Math.floor(u/4),j=Math.floor(v/4);return (j-i+n)%n>1&&(i-j+n)%n>1;});
   if(chord)withChord++;
   if(chord&&extra.some(e=>500n*e>W)&&BigInt(n*n-n-4)>W*BigInt(n-2))outsideOld++;
   if(n===161&&W===112n&&k===0){A(chord&&extra.includes(1n));witness="161 rows, half size 112 with twin weights 1/112 and 111/112; chords rows 0–80 and 1–81; positive gap"; }
}
console.log("PASS independent exact BigInt trace/inclusion-exclusion:",tests,"graphs,",subsets,"pinned subsets,",withChord,"chorded row graphs");
console.log("Covering more than prior two thresholds (relative to this ring):",outsideOld,"graphs");
console.log(witness);
