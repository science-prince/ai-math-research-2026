// Independent occurrence-to-block enumeration and exact marker tests for exponent partitions.
const K=x=>x.join(',');const cache=new Map(),mc=new Map();
function upper(x){let key=K(x);if(cache.has(key))return cache.get(key);let m=new Map([['',[]]]);
 for(const a of x){let n=new Map();for(const v of m.values()){let t=[...v,a].sort((a,b)=>a-b);n.set(K(t),t);for(let j=0;j<v.length;j++){if(j&&v[j-1]===v[j])continue;let t=v.slice();t[j]+=a;t.sort((a,b)=>a-b);n.set(K(t),t)}}m=n}
 cache.set(key,m);return m
}
function mu(x){let k=K(x);if(mc.has(k))return mc.get(k);let v=1n;if(x.length>1){v=0n;for(const [u,y] of upper(x))if(u!==k)v-=mu(y)}mc.set(k,v);return v}
function* parts(n,m=1){if(!n){yield [];return}for(let a=m;a<=n;a++)for(let p of parts(n-a,a))yield [a,...p]}
function sums(x){let s=new Set([0]);for(const a of x){let t=[...s].map(b=>a+b);for(const b of t)s.add(b)}return s}
function fact(n){let t=1n;for(let i=2;i<=n;i++)t*=BigInt(i);return t}
function mults(x){let r=new Map;for(const z of x)r.set(z,(r.get(z)||0)+1);return [...r.values()]}
function del(x,w){let t=x.slice();t.splice(t.indexOf(w),1);return t}
let count=[0,0,0,0,0,0,0,0],sumNew=0n,sumBeyond=0n,newly=[],more=[],dig=require('crypto').createHash('sha256');
for(let N=2;N<=20;N++)for(const W of parts(N)){
 count[0]++;let vals=[],iso=false,simple=false;
 for(const w of new Set(W)){
  let S=del(W,w),R=sums(S),C=[...R].filter(x=>R.has(x-w)).sort((a,b)=>a-b);
  if(!C.length)iso=true;if(C.length<=1)simple=true;
  let U=upper(S),good=true;
  for(const Y of upper(W).values()){
   let m=0;for(const y of new Set(Y))if(y>=w){let Z=del(Y,y);if(y>w)Z.push(y-w);Z.sort((a,b)=>a-b);if(U.has(K(Z)))m++}
   if(m!==1){good=false;break}
  }
  if(good){
   let z=fact(S.length),den=mults(S).reduce((u,v)=>u*fact(v),1n);
   if(W.length%2===0)z=-z;
   if(z%den!==0n||mu(W)!==z/den)throw Error('formula '+W);
   vals.push([w,C])
  }
 }
 if(vals.length){count[1]++;if(!iso){count[2]++;let m=mu(W);if(m<0n)m=-m;sumNew+=m;if(W.length-Math.max(...mults(W))>=3){count[6]++;sumBeyond+=m}if(simple)count[3]++;else count[4]++;
 if(W.length-Math.max(...mults(W))>=3&&N-2*Math.max(...W)>=4){count[5]++;count[7]+=Number(m);newly.push([W,mu(W).toString(),vals])}
 if(!simple)more.push([W,vals])}}
 dig.update(JSON.stringify([N,W,vals])+'\n');
}
console.log('COUNTS',JSON.stringify(count),'NEW_ABS_SUM',sumNew.toString(),'BEYOND_OLD_ABS_SUM',sumBeyond.toString(),'DIGEST',dig.digest('hex'));console.log('OUTSIDE_PRIOR',JSON.stringify(newly));console.log('BEYOND_SINGLETON_CRITERION',JSON.stringify(more));

for(let k=4;k<=9;k++){const bs=Array.from({length:k-1},(_,i)=>2*4**i),z=bs.reduce((a,b)=>a+b,0)-2*bs[1],W=[...bs,z].sort((a,b)=>a-b);if(mu(W)!==(k%2?1n:-1n)*fact(k-1))throw Error('primitive');console.log('PRIMITIVE',k,JSON.stringify(W),W.reduce((a,b)=>a+b,0),upper(W).size,mu(W).toString())}
for(const L of [6,7,10,30,100]){const W=[1,1,3,L,L+1];if(mu(W)!==12n)throw Error('root family');console.log('ROOT_FAMILY',L,upper(W).size,mu(W).toString())}
