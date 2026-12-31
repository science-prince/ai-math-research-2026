"use strict";
const A=require("node:assert/strict");
// Build edges in a different order from the Python audit, reading the green
// 5-cycles literally; search all stable subsets of the distinguished red cycle.
function check(m) {
 const n=5*m, link=(G,u,v)=>{G[u]|=1n<<BigInt(v);G[v]|=1n<<BigInt(u);};
 const G=Array(n).fill(0n), H=Array(n).fill(0n), bit=i=>1n<<BigInt(i), full=bit(n)-1n;
 const loops=Array.from({length:m},(_,i)=>{
   const v=5*i,w=5*((i+1)%m);
   return [v,v+2,v+4,w+1,w+3];
 });
 for(const c of loops)for(let i=0;i<5;i++)link(H,c[i],c[(i+1)%5]);
 let visits=0;
 for(let i=0;i<n;i++){
   link(G,i,(i+1)%n);
   const v=H[i];
   A.equal(v.toString(2).replace(/0/g,"").length,2);
 }
 for(let i=0;i<n;i++){A.equal(G[i]&H[i],0n);G[i]|=H[i];}
 function stable(p,S,Nc,Ng,first,last){
   if(p===n){
     if(first&&last)return;
     visits++;
     if(S!==0n)A.notEqual(Nc&~Ng,0n);
     return;
   }
   stable(p+1,S,Nc,Ng,first,false);
   if(!last)stable(p+1,S|bit(p),Nc|bit((p+n-1)%n)|bit((p+1)%n),Ng|H[p],p===0||first,true);
 }
 stable(0,0n,0n,0n,false,false);
 function connected(Del){
   const active=full&~Del;let found=active&-active;
   for(let i=0;i<n;i++){
     const orig=found;
     for(let v=0;v<n;v++)if((found&bit(v))!==0n)found|=G[v]&active;
     if(found===orig)return found===active;
   }
   throw Error("Flood must stabilize");
 }
 let del=0;
 function rec(d,b,k){
  A.ok(connected(b));del++;
  if(k) for(let j=d;j<n;j++)rec(j+1,b|bit(j),k-1);
 }
 rec(0,0n,3);
 for(let x=0;x<n;x++)A.ok(!connected(G[x]));
 function edgeSet(P){return new Set(P.map((v,i)=>[v,P[(i+1)%n]].sort((a,b)=>a-b).join(":")));}
 const c0=Array.from({length:n},(_,i)=>i), ec0=edgeSet(c0);
 const c1=c0.slice();[c1[2],c1[3]]=[c1[3],c1[2]];
 for(let i=0;i<n;i++)A.ok((G[c1[i]]&bit(c1[(i+1)%n]))!==0n);
 const ec1=edgeSet(c1);A.ok([...ec1].some(e=>!ec0.has(e)));
 console.log("m="+m+" n="+n+" all "+visits+" stable subsets (empty included) audited; all "+del+
   " deletions of <=3 vertices connected; all vertex-neighbourhood 4-cuts verified; switch verified.");
}
for(const m of [3,4,5])check(m);
console.log("PASS");
