"use strict";
const assert=require("node:assert/strict");
const mod=(x,m)=>(x%m+m)%m;
const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
const bit=(x,j)=>(x>>j)&1;
function lift(next,prev,maxgap,per){
 const cyc=new Int16Array(per);cyc.fill(-1);const ht=new Int32Array(per),wind=[];
 for(let r=0;r<per;r++)if(cyc[r]<0){
  let id=wind.length,x=r,j=r;
  do{assert(cyc[j]<0);cyc[j]=id;ht[j]=Math.floor(x/per);let y=next(x);assert(y>x&&prev(y)===x);x=y;j=mod(x,per);}while(j!==r);
  assert((x-r)%per===0);wind.push((x-r)/per);
 }
 const offset=[];let total=0;for(let w of wind){offset.push(total);total+=w;}
 const identifier=x=>{let r=mod(x,per),i=cyc[r];return offset[i]+mod(Math.floor(x/per)-ht[r],wind[i]);};
 const map=new Int16Array(total);map.fill(-1);const reps=[];
 for(let x=-maxgap;x<0;x++)if(next(x)>=0){let id=identifier(x);assert(map[id]===-1);map[id]=reps.length;reps.push(x);}
 assert(reps.length===total);
 const lab=x=>{let i=map[identifier(x)];assert(i>=0);return i;};
 let ord=wind.reduce(lcm,1);
 return {lab,reps,ord,shift:reps.map(x=>lab(x+per))};
}
function activeSets(F,d,per,parity){const T=x=>F(x+d),Ti=x=>F(x)-d;
 let v=lift(T,Ti,2*d,per),n=v.reps.length;assert(n===d&&n<=15);
 let Q=per*v.ord,adj=new Uint16Array(n);
 for(let x=0;x<Q;x++){const j=v.lab(x),h=v.lab(F(x));assert(j!==h);adj[j]|=1<<h;adj[h]|=1<<j;}
 let sets=[];
 function rec(j,A,block,pc){if(j===n){if(pc%2===parity)sets.push(A);return;}rec(j+1,A,block,pc);if(!(block&(1<<j)))rec(j+1,A|(1<<j),block|adj[j],pc+1);}
 rec(0,0,0,0);
 return {v,Q,sets,adj};
}
function cross(H,maxgap){let c=0;for(let x=-maxgap;x<0;x++)if(H(x)>=0)c++;return c;}
function pop(A){let n=0;while(A){A&=A-1;n++;}return n;}
function periodic(fn,P){const d=new Int16Array(P);for(let i=0;i<P;i++)d[i]=fn(i)-i;return x=>x+d[mod(x,P)];}
function test(m){
 let stats={m,signs:0,first2:0,thirds:0,fourths:0,fourthActiveCounts:{},fifthNonexcluded:0,contactGraphComplete:0,missingEdgeHistogram:{},fourthGraphMaxIndependent:0,singletonEasy:0,singletonHard:0,hardDirectFails:0,hardOnlyParityCollisions:0},examples=[];
 let S=m+1,S4=m+2,L=m+3;
 for(let b=0;b<(1<<m);b++){
  let f=x=>{let r=mod(x,2*m);return bit(b,r%m)^(r>=m?1:0);};
  let F=x=>f(x)?x+m:x-m,E=x=>2*x-F(x);
  if(cross(E,m)%2)continue;stats.signs++;
  let {v,Q,sets}=activeSets(F,S,2*m,0);
  for(let A of sets){if(!A)continue;
   let a=x=>bit(A,v.lab(x)),G=x=>a(x)?x+S:a(x-S)?x-S:F(x);
   if(cross(G,S)%2)continue;stats.first2++;
   let N=periodic(x=>a(x)?F(x):x+S,Q),R=periodic(x=>a(x-S)?F(x):x-S,Q);
   let q=lift(x=>N(N(x)),x=>R(R(x)),2*S,Q),M=q.reps.length;
   assert(M===2*(S-pop(A)));
   let partner=q.reps.map(x=>q.lab(N(x))),path=new Int8Array(M),pn=0;
   for(let i=0;i<M;i++)if(i<partner[i]){path[i]=pn+1;path[partner[i]]=-(pn+1);pn++;}
   let Q3=Q*q.ord;assert(Q3<1000000);
   for(let B=0;B<(1<<pn);B++){
    let H=x=>{let j=path[q.lab(x)];return (j>0)===!!bit(B,Math.abs(j)-1)?N(x):R(x);};
    if(cross(H,S)%2)continue;stats.thirds++;
    let R3=periodic(x=>H(x)===N(x)?R(x):N(x),Q3);
    let w=activeSets(R3,S4,Q3,1);
    let missing=S4*(S4-1)/2-Array.from(w.adj).reduce((x,y)=>x+pop(y),0)/2;
    stats.missingEdgeHistogram[missing]=(stats.missingEdgeHistogram[missing]||0)+1;
    if(missing===0)stats.contactGraphComplete++;
    stats.fourthGraphMaxIndependent=Math.max(stats.fourthGraphMaxIndependent,...w.sets.map(pop));
    for(let C of w.sets){
     let O=x=>bit(C,w.v.lab(x)),G4=x=>O(x)?x+S4:O(x-S4)?x-S4:R3(x);
     if(cross(G4,S4)%2)continue;
     stats.fourths++;if(stats.fourths%10000===0)console.log(JSON.stringify({progress:stats.fourths,thirds:stats.thirds,graph:stats.contactGraphComplete}));stats.fourthActiveCounts[pop(C)]=(stats.fourthActiveCounts[pop(C)]||0)+1;
     let P=w.Q;
     if(pop(C)===1){
      let x=w.v.reps[31-Math.clz32(C)],start=x,par=0,hit=0;
      do{let y=R3(x+S4);assert(y>x&&O(y));if(y-x>=S4+2)hit|=1<<par;x=y;par^=1;if(hit===3)break;}while(mod(x-start,P)!==0||par!==0);
      if(hit===3){stats.singletonEasy++;continue;}stats.singletonHard++;
     }
     let N4=periodic(x=>O(x)?R3(x):x+S4,P),R4=periodic(x=>O(x-S4)?R3(x):x-S4,P);
     let u=lift(x=>R4(x+L),x=>N4(x)-L,2*L,P),n4=lift(x=>N4(N4(x)),x=>R4(R4(x)),2*S4,P),K=u.reps.length,M4=n4.reps.length;
     assert(K===pop(C)+1&&M4===2*(S4-pop(C)));
     let direct=new Uint8Array(K);
     for(let x=0;x<P;x++){
       const a=u.lab(x),b=u.lab(x+L);
       if(a!==b)continue;
       let c=a;do{direct[c]=1;c=u.shift[c];}while(c!==a);
     }
     const misses=direct.reduce((s,x)=>s+(x?0:1),0);if(misses){stats.hardDirectFails++;stats.hardOnlyParityCollisions+=misses;}
     let inv=n4.reps.map(x=>n4.lab(N4(x))),inc=new Uint8Array(K*M4);
     for(let x=0;x<P;x++){let i=u.lab(x),j=n4.lab(x);while(!inc[i*M4+j]){inc[i*M4+j]=1;i=u.shift[i];j=n4.shift[j];}}
     let survivor=[];
     for(let i=0;i<K;i++){let ok=true;for(let j=0;j<M4;j++)if(inc[i*M4+j]&&inc[i*M4+inv[j]]){ok=false;break;}if(ok)survivor.push(i);}
     if(survivor.length){stats.fifthNonexcluded++;let ex={m,b,A,B,C,Q,Q3,P,K,M4,survivor};console.log(JSON.stringify({firstException:ex,stats}));process.exit(0);}
    }
   }
  }
 }
 console.log(JSON.stringify({stats,examples}));
}
for(let m of process.argv.slice(2).map(Number))test(m);
