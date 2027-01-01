'use strict';
const assert=require('node:assert/strict');
const edge=[
  [[0],[0,5],[1],[3,4],[5],[4,5]],
  [[0,1],[2],[1,2],[0],[0,5],[1]]
];
const add=(x,y)=>x+y;
const total=x=>x.reduce(add,0n);
function advance(v,b){
  const out=Array(6).fill(0n);
  for(let i=0;i<6;i++) for(const j of edge[b][i]) out[j]+=v[i];
  return out;
}
function cap(x){
  let s=total(x), m=x.reduce((a,b)=>a>b?a:b,0n);
  return s/2n<s-m?s/2n:s-m;
}
function bits(v){
  let m=0; for(let i=0;i<6;i++) if(v[i]>0n)m|=1<<i; return m;
}
const subsets=Array.from({length:64},(_,m)=>Array.from({length:64},(_,i)=>i).filter(i=>(i&m)===i));
function compress(pool){
  const bags=Array.from({length:64},()=>[]);
  const unique=new Map();
  for(const p of pool) unique.set(p.join('/'), [total(p),p]);
  const sorted=[...unique.values()].sort((a,b)=>(a[0]<b[0]?-1:(a[0]>b[0]?1:0)));
  let out=[];
  search: for(const [,p] of sorted){
    const m=bits(p);
    for(const q of subsets[m]){
      for(const x of bags[q]){
        if(x[0]<=p[0]&&x[1]<=p[1]&&x[2]<=p[2]&&x[3]<=p[3]&&x[4]<=p[4]&&x[5]<=p[5])
          continue search;
      }
    }
    bags[m].push(p); out.push(p);
  }
  return out;
}
let f=[];
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++) f.push(Array.from({length:6},(_,x)=>x===i||x===j?1n:0n));
const terms=Number(process.argv[2]??256);
const max=(a,b)=>a>b?a:b;
let brute=f.slice();
const all=[];
for(let j=1;j<=terms;j++){
  f=compress(f.flatMap(v=>[advance(v,0),advance(v,1)]));
  let capMin=f.reduce((x,y)=>cap(y)<x?cap(y):x,cap(f[0]));
  if(j<=12){brute=brute.flatMap(v=>[advance(v,0),advance(v,1)]);assert.equal(brute.reduce((x,y)=>cap(y)<x?cap(y):x,cap(brute[0])),capMin);}
  if([4,16,64,128,256,384,terms].includes(j))console.log(j,f.length,capMin.toString(), 'above sqrt2^len',capMin>1n<<BigInt(Math.floor(j/2)));
  all.push([j,f.length,capMin.toString()]);
}
if(terms>=256) assert(BigInt(all[255][2])>1n<<128n);
if(terms>=384){const val=BigInt(all[383][2]); assert(val**5n > 1n<<964n);}
