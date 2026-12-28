'use strict';
const crypto=require('node:crypto');
const pop=x=>{let t=0;for(;x;x&=x-1)t++;return t};
const hsh=crypto.createHash('sha256');
const say=x=>{const line=JSON.stringify(x);hsh.update(line+'\n');console.log(line)};
function C(n,k){let x=1;for(let i=1;i<=k;i++)x=x*(n-i+1)/i;return Math.round(x);}
let seed=0x2317cc19;
const rnd=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
for(let d=0;d<=7;d++){
 const N=1<<d,M=3**d,lp=new Uint8Array(M),qp=new Uint8Array(M);
 const c0=new Int16Array(M).fill(-1),c1=new Int16Array(M),parents=[],F=new Uint8Array(N);
 const p3=Array.from({length:d},(_,i)=>3**i);
 for(let q=0;q<M;q++){
   let x=q,p=[];
   for(let i=0;i<d;i++,x=(x/3)|0){
     const b=x%3;
     if(b===2)lp[q]|=1<<i;
     if(b===1)qp[q]|=1<<i;
     if(b!==0)p.push(q-b*p3[i]);
     else if(c0[q]<0){c0[q]=q+p3[i];c1[q]=q+2*p3[i];}
   }
   parents.push(p);
 }
 const paths=[];
 function path(u,steps,lasts){
   if(u===N-1){const inv=new Int16Array(N).fill(-1);for(let k=0;k<=d;k++)inv[steps[k]]=k;paths.push([steps,lasts,inv]);return}
   for(let i=0;i<d;i++)if(!(u>>i&1)){const v=u|(1<<i);path(v,steps.concat(v),lasts.concat(1<<i));}
 }
 path(0,[0],[0]);
 let totalMarked=0,totalPlain=0,totalTree=0,totalTreeSteps=0,pTests=0,chains=0;
 const stop=d<=4?2**N:d===5?10000:d===6?3200:900;
 const on=new Uint8Array(M),weight=new Uint32Array(M);
 const ranks=new Uint8Array(N);for(let i=0;i<N;i++)ranks[i]=pop(i);
 const depth=new Uint8Array(N);
 for(let trial=0;trial<stop;trial++){
   if(d<=4){for(let x=0;x<N;x++)F[x]=trial>>>x&1;}
   else if(trial%2===0){const th=rnd()%100;for(let x=0;x<N;x++)F[x]=(rnd()%100)<th;}
   else{
     F.fill(1);const r=1+rnd()%Math.min(d,4),th=rnd()%100;
     for(let x=0;x<N;x++)if(ranks[x]<=r&&rnd()%100<th)F[x]=0;
   }
   const holes=Array.from(F.keys()).filter(x=>!F[x]);
   if(!holes.length)continue;
   for(let q=M-1;q>=0;q--)on[q]=c0[q]<0?F[lp[q]]:on[c0[q]]&on[c1[q]];
   const primes=[];
   for(let q=0;q<M;q++)if(on[q]&&!parents[q].some(p=>on[p]))primes.push(q);
   weight.fill(0);
   const pathCut=d<=5?paths.length:Math.min(paths.length,128);
   for(let selected=0;selected<pathCut;selected++){
     const [steps,lasts,inv]=paths[pathCut===paths.length?selected:rnd()%paths.length];
     chains++;
     let occupied=0;const zeros=new Set();
     let filled=false;
     for(const q of primes){
       const L=lp[q],J=qp[q],i=inv[L],j=ranks[J];
       if(j===0){
         if(i>=0){occupied++;totalPlain++;weight[q]++;}
       }else if(j===1){
         const e=inv[L|J];
         if(e>=1&&lasts[e]===J){occupied++;totalMarked++;weight[q]++;}
       }else if(i>=0){
         if(!filled)for(const H of holes){
           let z=0;while(z<d&&(steps[z+1]&H)===steps[z+1])z++;
           depth[H]=z;
         }
         filled=true;
         if(zeros.has(J))throw Error('same zero set across different ranks');
         zeros.add(J);totalTree++;
         let harvested=0;
         while(harvested!==J){
           let dep=-1,H0=-1;
           for(const H of holes)if(!(H&harvested)&&depth[H]>dep){H0=H;dep=depth[H];}
           if(H0<0||dep<i||!(H0&J&~harvested))throw Error('priority witness misses needed zero');
           const z=H0&J&~harvested;harvested|=(z&-z);totalTreeSteps++;
         }
       }
     }
     if(occupied>1)throw Error('chain collision');
   }
   if(pathCut===paths.length){
     for(const q of primes){
       const j=ranks[qp[q]],s=ranks[lp[q]|qp[q]];
       if(j<=1){
         const den=C(d,s)*(j===1?s:1);
         if(weight[q]*den!==paths.length)throw Error('exact incidence mismatch');
         pTests++;
       }
     }
   }
 }
 say({d,truthTables:stop,exhaustive:d<=4,chains,totalPlain,totalMarked,totalTree,totalTreeSteps,pTests});
}
console.log('DIGEST',hsh.digest('hex'));
