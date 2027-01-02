"use strict";
// For each orientation, compare the minimum root-extension matching with
// a hitting number of directed two-edge paths. No existing robust table read.
const assert=require("node:assert/strict");
function pc(m){let c=0;while(m){m&=m-1;c++;}return c;}
// Literal copy of orientationTable from the archived robust audit,
// only the name differs. It is compared bit for bit against the new method.
function priorOrientationTable(type){
 const sizes=type.split("+").map(Number),E=[];
 let u=0;
 for(const m of sizes){for(let j=0;j<m;j++)E.push([u+j,u+(j+1)%m]);u+=m;}
 assert.equal(u,10);
 const M=[];
 for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let k=j+1;k<10;k++)
    if(new Set([...E[i],...E[j],...E[k]]).size===6)M.push((1<<i)|(1<<j)|(1<<k));
 const ok=new Uint8Array(1024),f=new Uint16Array(1024),b=new Uint16Array(1024);
 for(let U=0;U<1024;U++){
   ok[U]=+M.some(m=>(m&U)===m);
   for(let j=0;j<10;j++){
      const [a,c]=E[j],x=U>>a&1,y=U>>c&1;
      if(x&&!y)f[U]|=1<<j;if(!x&&y)b[U]|=1<<j;
   }
 }
 const R=new Uint8Array(1024);
 for(let d=0;d<1024;d++){
   let r=1;
   for(let U=0;U<1024;U++)if(!ok[1023^((d&f[U])|(~d&b[U]))]){r=0;break;}
   R[d]=r;
 }
 return R;
}
const ranges=["10","3+7","4+6","5+5","3+3+4","3+C5+P2","P10","P4+P3+P3","3+3+3","5+P5"];
function build(type){
 const ps=type.split("+"),edges=[];let n=0;
 for(const s of ps){
   const q=+s.replace(/^[CP]/,""), path=s.startsWith("P");
   for(let i=0;i<(path?q-1:q);i++)edges.push([n+i,n+(i+1)%q]);
   n+=q;
 }
 return {n,edges};
}
function audit(type){
 const legacy=['10','3+7','4+6','5+5','3+3+4'].includes(type)?priorOrientationTable(type):null;
 const {n,edges}=build(type),m=edges.length;
 const conflict=edges.map(([a,b])=>edges.reduce((u,[c,d],i)=>u|(+([c,d].includes(a)||[c,d].includes(b))<<i),0));
 const sizes=new Int8Array(1<<m), full=(1<<m)-1;
 for(let S=1;S<=full;S++){
   const j=31-Math.clz32(S&-S);
   sizes[S]=Math.max(sizes[S^(1<<j)],1+sizes[S&~conflict[j]]);
 }
 const all=[...Array(1<<n).keys()].sort((a,b)=>pc(a)-pc(b));
 let cases=0; const hist=Array(Math.floor(n/2)+1).fill(0);
 for(let d=0;d<=full;d++){
   const directed=edges.map(([a,b],i)=>d>>i&1?[a,b]:[b,a]);
   const next=Array.from({length:n},()=>[]);
   for(const [a,b] of directed)next[a].push(b);
   const paths=[];
   for(const [a,b] of directed)for(const c of next[b])paths.push((1<<a)|(1<<b)|(1<<c));
   const tau=pc(all.find(S=>paths.every(P=>P&S)));
   let worst=n;
   for(let U=0;U<1<<n;U++){
      let good=full;
      for(let j=0;j<m;j++){
        const [a,b]=directed[j];
        if(U>>a&1 && !(U>>b&1))good^=1<<j;
      }
      worst=Math.min(worst,sizes[good]);
      cases++;
   }
   assert.equal(tau,worst,JSON.stringify({type,d,tau,worst}));
   if(legacy)assert.equal(legacy[d],+(tau>=3),JSON.stringify({type,d,tau}));
   hist[tau]++;
 }
 return {type,n,comparedToExistingTable:legacy!==null,orients:full+1,rootCases:cases,byGuarantee:hist,robust3:hist.slice(3).reduce((a,b)=>a+b,0)};
}
let cases=0,orients=0;
for(const t of ranges) {
 const z=audit(t);console.log(JSON.stringify(z));
 cases+=z.rootCases;orients+=z.orients;
}
console.log(JSON.stringify({cases,orients}));
