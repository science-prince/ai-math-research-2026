#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
let pairsCache=new Map(),permsCache=new Map();
function pairs(n){if(!pairsCache.has(n)){let E=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)E.push([a,b]);pairsCache.set(n,E)}return pairsCache.get(n);}
function perm(g){if(!permsCache.has(g)){const r=[];function f(a,U){if(a.length===g){r.push(a);return}for(let i=0;i<g;i++)if(!(U>>i&1))f([...a,i],U|(1<<i));}f([],0);permsCache.set(g,r);}return permsCache.get(g);}
function pc(u){u=u-((u>>>1)&0x55555555);u=(u&0x33333333)+((u>>>2)&0x33333333);return (((u+(u>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function pcB(b){return pc(Number(b&0xffffffffn))+pc(Number(b>>32n));}
function key(n,H) {
 const E=pairs(n); let deg=Array(n).fill(0),idx=Array.from({length:n},()=>Array(n)),best=Infinity;
 E.forEach(([a,b],i)=>{idx[a][b]=idx[b][a]=i;if(H>>i&1){deg[a]++;deg[b]++;}});
 const L=new Map();for(let v=0;v<n;v++){let c=deg[v];if(!L.has(c))L.set(c,[]);L.get(c).push(v);}
 const groups=[...L.entries()].sort((a,b)=>a[0]-b[0]).map(a=>a[1]);
 const sig=[];
 function run(k){if(k===groups.length){
   let J=0;
   for(let i=0;i<E.length;i++){const [a,b]=E[i];if(H>>idx[sig[a]][sig[b]]&1)J|=1<<i;}
   best=Math.min(best,J);return;
 }
 const block=groups[k];for(const p of perm(block.length)){for(const i of p)sig.push(block[i]);run(k+1);sig.length-=block.length;}
 }
 run(0);return best;
}
// canonical universe by one-vertex extension of all previous graphs
function universe(n,prev){const a=pairs(n-1),b=pairs(n), lookup=Array.from({length:n},()=>Array(n));b.forEach(([u,v],i)=>lookup[u][v]=lookup[v][u]=i);const got=new Set();
  for(const H of prev){
   let H0=0;for(let i=0;i<a.length;i++)if(H>>i&1){const [u,v]=a[i];H0|=1<<lookup[u][v];}
   for(let em=0;em<1<<(n-1);em++){
    let J=H0;for(let i=0;i<n-1;i++)if(em>>i&1)J|=1<<lookup[i][n-1];got.add(key(n,J));
   }
  }return [...got].sort((a,b)=>a-b);
}
function vc(n,H){
 const E=pairs(n);let best=n;
 for(let U=0;U<1<<n;U++)if(pc(U)<best&&E.every(([u,v],i)=>!(H>>i&1)||(U>>u&1)||(U>>v&1)))best=pc(U);
 return best;
}
function makeSolver(s,t,adjacent){
 const n=s+t,E=pairs(n),id=Array.from({length:n},()=>Array(n)),T=[],inc=Array.from({length:E.length},()=>[]);
 let privateMask=0n;
 E.forEach(([u,v],i)=>{id[u][v]=id[v][u]=i;if(v>=s&&(u!==s||v!==s+1||adjacent))privateMask|=1n<<BigInt(i)});
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  const q=[id[a][b],id[a][c],id[b][c]];
  const m=q.reduce((x,i)=>x|(1n<<BigInt(i)),0n); const i=T.length;T.push({m,v:[a,b,c]});q.forEach(e=>inc[e].push(i));
 }
 const degreeMasks=Array(n).fill(0n); E.forEach(([u,v],i)=>{const z=1n<<BigInt(i);degreeMasks[u]|=z;degreeMasks[v]|=z;});
 function ph(D){let m=privateMask; pairs(s).forEach(([a,b],i)=>{if(D>>i&1)m|=1n<<BigInt(id[a][b]);});return m;}
 function pack(D,k){
  let visits=0; const dead=new Set();let ans=[];
  function rec(m,tgt){
   visits++;
   if(tgt===0)return true;
   if(pcB(m)<3*tgt||degreeMasks.reduce((p,b)=>p+(pcB(m&b)>>1),0)<3*tgt)return false;
   const hash=(m<<5n)|BigInt(tgt);if(dead.has(hash))return false;
   let j=-1,can=null;
   for(let i=0;i<E.length;i++)if(m>>BigInt(i)&1n){
     const C=inc[i].filter(q=>(m&T[q].m)===T[q].m);
     if(can===null||C.length<can.length){can=C;j=i;if(can.length===0)break;}
   }
   if(j<0)return false;
   for(const k of can){ans.push(k);if(rec(m^T[k].m,tgt-1))return true;ans.pop();}
   if(rec(m^(1n<<BigInt(j)),tgt))return true;
   dead.add(hash);return false;
  }
  const ok=rec(ph(D),k);
  return {pack:ok?ans.map(x=>T[x].v):null,visits};
 }
 function verify(H,D,cover,Tp){
  const orig=ph(H),C=ph(D)^privateMask;
  let seen=0n, X=C;
  for(const e of cover){const i=id[e[0]][e[1]],b=1n<<BigInt(i);assert.ok((orig&b)!==0n);X|=b;}
  for(const [a,b,c] of Tp){const m=(1n<<BigInt(id[a][b]))|(1n<<BigInt(id[a][c]))|(1n<<BigInt(id[b][c]));assert.ok((m&orig)===m&&!(seen&m)&&((m&privateMask)|(m&C))===m);seen|=m;}
  for(const z of T)if(z.v[2]>=s&&(z.m&orig)===z.m)assert.ok((z.m&X)!==0n);
  assert.ok(pcB(X)<=2*Tp.length);
 }
 return {pack,verify};
}
function cert(s,H,solver,adjacent){const E=pairs(s),seen=new Set();let checks=0,work=0;
 const F0s=[0,H];
 for(let i=0;i<s;i++){
   let m=0;E.forEach(([a,b],j)=>{if((a===i||b===i)&&(H>>j&1))m|=1<<j;});F0s.push(m);
 }
 function look(F){if(seen.has(F))return null;seen.add(F);
    const D=H^F,CovN=vc(s,F),cnt=pc(D)+2*CovN+Number(adjacent),p=Math.ceil(cnt/2);
    const {pack,visits}=solver.pack(D,p);work+=visits;checks++;
    if(!pack)return null;
    let X=adjacent?[[s,s+1]]:[];
    for(let U=0;U<1<<s;U++)if(pc(U)===CovN&&E.every(([a,b],j)=>!(F>>j&1)||(U>>a&1)||(U>>b&1))){
      for(let i=0;i<s;i++)if(U>>i&1)X.push([i,s],[i,s+1]);break;
    }
    solver.verify(H,D,X,pack);
    return {H,D,F,cover:X,pack,checks,work};
 }
 for(const F of F0s){const z=look(F);if(z)return z;}
 for(const G of F0s.slice(2))for(let F=(G-1)&G;F;F=(F-1)&G){const z=look(F);if(z)return z;}
 for(let F=H;;F=(F-1)&H){const z=look(F);if(z)return z;if(!F||checks>=5000)break;}
 return {H,checks,work};
}
let U=[0];
for(let s=2;s<=Number(process.argv[2]??7);s++){
 U=universe(s,U);assert.equal(U.length,[null,1,2,4,11,34,156,1044,12346][s]);
 if(s<2)continue;
 const adjacent=process.argv[3]!=="false";const solver=makeSolver(s,2,adjacent);let failures=[],max=0,tot=0,total=0,all=0,clique=null;
 for(const H of U){
  const z=cert(s,H,solver,adjacent);max=Math.max(max,z.checks);tot+=z.checks;total+=z.work;
  if(!z.pack)failures.push(z.H);
  else if(!z.F)all++;
  if(failures.length>12)break;
  if(H===(1<<pairs(s).length)-1)clique=z;
 }
 console.log(JSON.stringify({s,adjacent,n:U.length,allPaid:all,maxCandidates:max,coverCandidates:tot,dfsNodes:total,failures,clique}));
}
