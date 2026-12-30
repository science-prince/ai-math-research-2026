// Independent direct occurrence groupings for numeric and pointed coarsening states.
const nkey=x=>x.join(','),pkey=X=>X[0]+'|'+X[1].join(',');
let cm=new Map,pc=new Map,memo=new Map,pmemo=new Map;
function upper(x){let key=nkey(x);if(cm.has(key))return cm.get(key);let m=new Map([['',[]]]);
for(const a of x){let n=new Map();for(const v of m.values()){let t=[...v,a].sort((a,b)=>a-b);n.set(nkey(t),t);for(let j=0;j<v.length;j++){if(j&&v[j-1]===v[j])continue;let t=v.slice();t[j]+=a;t.sort((a,b)=>a-b);n.set(nkey(t),t)}}m=n}
cm.set(key,m);return m}
function pointed(X){let key=pkey(X);if(pc.has(key))return pc.get(key);
let m=new Map([[pkey([X[0],[]]),[X[0],[]]]]);
for(const a of X[1]){let n=new Map();for(const [w,v] of m.values()){
 let t=[w+a,v];n.set(pkey(t),t);
 t=[w,[...v,a].sort((a,b)=>a-b)];n.set(pkey(t),t);
 for(let j=0;j<v.length;j++){if(j&&v[j-1]===v[j])continue;let l=v.slice();l[j]+=a;l.sort((a,b)=>a-b);t=[w,l];n.set(pkey(t),t)}
}m=n}pc.set(key,m);return m}
function mu(x){let k=nkey(x);if(memo.has(k))return memo.get(k);let v=1n;if(x.length>1){v=0n;for(const [u,y] of upper(x))if(u!==k)v-=mu(y)}memo.set(k,v);return v}
function pmu(x){let k=pkey(x);if(pmemo.has(k))return pmemo.get(k);let v=1n;if(x[1].length){v=0n;for(const [u,y] of pointed(x))if(u!==k)v-=pmu(y)}pmemo.set(k,v);return v}
function* parts(n,m=1){if(!n){yield [];return}for(let a=m;a<=n;a++)for(let p of parts(n-a,a))yield [a,...p]}
function sums(x){let s=new Set([0]);for(const a of x){let t=[...s].map(b=>a+b);for(const b of t)s.add(b)}return s}
function fact(n){let t=1n;for(let i=2;i<=n;i++)t*=BigInt(i);return t}
function mults(x){let r=new Map;for(const z of x)r.set(z,(r.get(z)||0)+1);return [...r.values()]}
function del(x,w){let t=x.slice();t.splice(t.indexOf(w),1);return t}
const forget=X=>[X[0],...X[1]].sort((a,b)=>a-b);
function ck(b,s){if(!b)throw Error(s)}
function maxleft(S,w){
 let d=new Map([[w,{n:0,A:[w],B:[],L:[]}]]);
 for(const a of S){let e=new Map();let put=(k,v)=>{if(v.n>(e.get(k)?.n??-1))e.set(k,v)};
 for(const [k,v] of d){put(k+a,{n:v.n,A:[...v.A,a],B:v.B,L:v.L});put(k-a,{n:v.n,A:v.A,B:[...v.B,a],L:v.L});put(k,{n:v.n+1,A:v.A,B:v.B,L:[...v.L,a]})}d=e}
 let wt=d.get(0);return [Math.max(0,wt?.n??-1),wt]
}
let dist=new Map(),dist17=new Map(),count=0,mark=0,count17=0,mark17=0,digest=require('crypto').createHash('sha256');
for(let N=1;N<=20;N++){for(const W of parts(N)){
 count++;if(N<=17)count17++;
 for(const w of new Set(W)){
  let S=del(W,w),P=pointed([w,S]),F=new Map;
  for(const z of P.values()){let y=nkey(forget(z));if(!F.has(y))F.set(y,new Set());F.get(y).add(z[0])}
  let rank=0;for(const [y,v] of F)if(v.size>1)rank=Math.max(rank,y.split(',').length);
  let [d,wt]=maxleft(S,w);ck(rank===(d?d+1:0),'rank '+W+' '+w);
  if(d){let a=wt.A.reduce((x,y)=>x+y,0),b=wt.B.reduce((x,y)=>x+y,0);ck(a===b&&wt.L.length===d,'witness');let Y=[a,b+wt.L[0],...wt.L.slice(1)].sort((a,b)=>a-b);ck(Y.length===rank&&F.get(nkey(Y)).has(a)&&F.get(nkey(Y)).has(b+wt.L[0]),'lower witness')}
  mark++;dist.set(d,(dist.get(d)||0)+1);if(N<=17){mark17++;dist17.set(d,(dist17.get(d)||0)+1)}
  digest.update(JSON.stringify([N,W,w,d,rank])+'\n')
 }
}pc.clear()}
console.log('FULL',count,mark,'distribution',JSON.stringify([...dist].sort((a,b)=>a[0]-b[0])),'digest',digest.digest('hex'));console.log('N_LE_17',count17,mark17,'distribution',JSON.stringify([...dist17].sort((a,b)=>a[0]-b[0])));
