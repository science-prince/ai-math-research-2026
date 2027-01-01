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
function makeSolver(s,t){
 const n=s+t,E=pairs(n),id=Array.from({length:n},()=>Array(n)),T=[],inc=Array.from({length:E.length},()=>[]);
 let privateMask=0n;
 E.forEach(([u,v],i)=>{id[u][v]=id[v][u]=i;if(v>=s)privateMask|=1n<<BigInt(i)});
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  const q=[id[a][b],id[a][c],id[b][c]];
  const m=q.reduce((x,i)=>x|(1n<<BigInt(i)),0n); const i=T.length;T.push({m,v:[a,b,c]});q.forEach(e=>inc[e].push(i));
 }
 const degreeMasks=Array(n).fill(0n); E.forEach(([u,v],i)=>{const z=1n<<BigInt(i);degreeMasks[u]|=z;degreeMasks[v]|=z;});
 function ph(D){let m=privateMask; pairs(s).forEach(([a,b],i)=>{if(D>>BigInt(i)&1n)m|=1n<<BigInt(id[a][b]);});return m;}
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

const solver=makeSolver(9,2);
let total=0,nn=0,ms=0,rows=[];
for(let u=5;u<=9;u++){
  const c=1+2*(9-u),core=BigInt(0);
  let D0=core,R=[];
  pairs(9).forEach(([a,b],i)=>{const z=1n<<BigInt(i);if(b<u)D0|=z;else R.push(z);});
  let m=Math.min(R.length,38-3*c-pcB(D0)),cts=0,wn=0;
  function scan(D,j,d){
    const k=Math.ceil((pcB(D)+c)/2), res=solver.pack(D,k);
    assert.equal(res.pack,null,[u,c,D.toString(),k]);cts++;total++;nn+=res.visits;wn+=res.visits;
    ms=Math.max(ms,res.visits);if(!d)return;
    for(let i=j;i<R.length;i++)scan(D|R[i],i+1,d-1)
  }
  if(m>=0)scan(D0,0,m);
  rows.push([u,c,m,cts,wn]);
}
assert.equal(total,389);
console.log(JSON.stringify({rows,total,dfs_nodes:nn,max_nodes:ms}));
