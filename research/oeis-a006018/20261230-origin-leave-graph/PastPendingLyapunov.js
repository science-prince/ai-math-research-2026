"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto");
function energy(A,m,r){
 let L=m+r-1,c=new Map(),E=0,top=L;
 for(let lane of A)for(let g of lane){c.set(g,(c.get(g)||0)+1);top=Math.max(top,g);}
 for(let g=1;g<=top;g++){let f=g<=m?r:Math.max(0,L+1-g);E+=Math.abs((c.get(g)||0)-f);}
 return {E,c,top};
}
function step(A,m,r){
 let L=m+r-1,{E,c}=energy(A,m,r),S=new Set(),newA=[],M=0,R=0,Mminus=0;
 for(let old of A){let g=0;for(let a of old)if(a>=m&&!S.has(a))g=Math.max(g,a);
  let u=[];for(let a of old)if(a!==g)u.push(a+1);if(g===0)u.push(1);else{S.add(g);if(g>L)R++;}
  newA.push(u);
 }
 let k=0;for(let g=L;g>=m;g--)if(!S.has(g)){
  M++;k++;let e=(c.get(g)||0)-(L+1-g);assert(e<=R-k);if(e<0)Mminus++;
 }
 let Ep=energy(newA,m,r).E;
 assert.equal(Ep-E,Math.abs(M-R)+M-R-2*Mminus);assert(Ep<=E);
 assert.equal(S.size,r-M+R);assert.equal(newA.filter(a=>a.includes(1)).length,r+M-R);
 return {E,Ep,newA,M,R,Mminus};
}
let exhaustive=[];
for(let [m,r,w] of [[1,1,4],[2,1,5],[1,2,4],[2,2,4],[3,2,4]]){
 let eq=0,desc=0,zero=0,K=1<<(w*2*r);
 for(let a=0;a<K;a++){
  let A=Array.from({length:2*r},(_,i)=>Array.from({length:w},(_,j)=>j+1).filter((g,j)=>a>>>(w*i+j)&1)),
      u=step(A,m,r);
  if(u.E===u.Ep)eq++;else desc++;
  if(u.E===0){zero++;assert.equal(u.Ep,0);}
 }
 exhaustive.push({m,r,w,K,eq,desc,zero});
}
let seed=73205081;
function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
let random={runs:20000,steps:0,birthChecks:0,oldChecks:0,maxE:0};
for(let i=0;i<random.runs;i++){
 let m=1+rnd(8),r=1+rnd(5),L=m+r-1,w=L+1+rnd(9),
 A=Array.from({length:2*r},()=>Array.from({length:w},(_,j)=>j+1).filter(()=>rnd(5)===0)),E=energy(A,m,r).E;
 random.maxE=Math.max(random.maxE,E);
 for(let n=0;n<60;n++){
  for(let lane of A)for(let g of lane){
   let b=n-g;
   if(b>=0||b+L+1>=0){assert(g<=L+E);random.birthChecks++;}
   else{assert(n<=E-1);random.oldChecks++;}
  }
  let u=step(A,m,r);assert(u.E<=E);A=u.newA;random.steps++;
 }
}
function real(k,J,limit){
 const m=4*k,L=m+3,t=2*m-1,Q=t+7,r=4;
 let A=Array.from({length:Q+1},()=>new Set()),firstZero=null,Es=[],past=null,lastEnergy=null,internalAtJ=0,maturityChecks=0;
 let digest=crypto.createHash("sha256");
 for(let n=3;n<limit;n++){
  let stop=Math.min(n-1,Q),used=new Set(),M=[],U=[];
  for(let a=1;a<=stop;a++)if(!used.has(a)){
   let b=Infinity;for(let z of A[a])if(z>a&&!used.has(z))b=Math.min(b,z);
   if(b===Infinity)U.push(a);else{used.add(a);used.add(b);M.push([a,b]);}
  }
  if(n>=J){
   let internal=0;for(let a=1;a<=Q;a++)for(let z of A[a])if(z<=Q)internal++;
   if(n===J)internalAtJ=internal;
   assert.equal(internal,0);
   let lower=M.filter(([a])=>a<t).map(([a,b])=>n-b).sort((a,b)=>a-b);
   assert.deepEqual(lower,Array.from({length:m-1},(_,i)=>i+1));
   const block=A.slice(t,Q+1).map(s=>[...s].map(b=>n-b));
   if(past!==null)for(let i=0;i<block.length;i++)assert.deepEqual([...block[i]].sort((a,b)=>a-b),[...past[i]].sort((a,b)=>a-b));
   let u=step(block,m,r),realClosed=M.filter(([a])=>a>=t).map(([a,b])=>[a,n-b]);
   let future=block.map((s,i)=>s.filter(g=>!realClosed.some(([a,h])=>a===i+t&&g===h)).map(g=>g+1).concat(U.includes(i+t)?[1]:[]));
   assert.deepEqual(u.newA.map(s=>s.sort((a,b)=>a-b)),future.map(s=>s.sort((a,b)=>a-b)));
   if(u.E!==lastEnergy){Es.push([n,u.E]);lastEnergy=u.E;}
   if(u.E===0&&firstZero===null)firstZero=n;
   digest.update(JSON.stringify([n,u.E,realClosed])+"\n");past=u.newA;maturityChecks++;
   if(firstZero!==null&&n>=firstZero+128)break;
  }
  for(let [a,b]of M){assert(A[a].delete(b));if(b<=Q)assert(A[b].delete(a));}
  for(let a of U){A[a].add(n);if(n<=Q)A[n].add(a);}
 }
 return {k,m,J,internalAtJ,firstZero,maturityChecks,Es,digest:digest.digest("hex")};
}
console.log(JSON.stringify({exhaustive,random}));
for(let [k,J] of [[1,29],[2,147],[3,243],[4,6297],[5,9655],[6,7077],[7,8691],[8,34888]])console.log(JSON.stringify(real(k,J,Math.max(150000,J+50000))));
