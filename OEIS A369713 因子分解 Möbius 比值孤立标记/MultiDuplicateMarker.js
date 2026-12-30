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
function dleft(S,w){let d=new Map([[w,0]]);for(const a of S){let e=new Map();let put=(k,v)=>{if(v>(e.get(k)??-1))e.set(k,v)};for(const [k,v] of d){put(k+a,v);put(k-a,v);put(k,v+1)}d=e}return Math.max(0,d.get(0)??-1)}
function lex(a,b){for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length}
let rcache=new Map();
function refines(X,Y){
 let key=pkey(X)+'>'+pkey(Y);if(rcache.has(key))return rcache.get(key);
 let [m,S]=X,[n,T]=Y;if(m>n||S.length<T.length){rcache.set(key,false);return false}
 // exact partition of original unmarked occurrence bitmask into target capacities; first cap is mark deficit.
 let caps=[n-m,...T],N=1<<S.length,sm=new Int32Array(N);for(let j=1;j<N;j++){let b=j&(-j),i=31-Math.clz32(b);sm[j]=sm[j^b]+S[i]}
 let memo=new Map();
 function go(i,mask){if(i===caps.length)return mask===0;let k=i+'|'+mask;if(memo.has(k))return memo.get(k);let okay=false;
 if(caps[i]===0)okay=go(i+1,mask);else for(let t=mask;t;t=(t-1)&mask){if(sm[t]===caps[i]&&go(i+1,mask^t)){okay=true;break}}
 memo.set(k,okay);return okay}
 let v=go(0,N-1);rcache.set(key,v);return v
}
let cases=[[4,[0,1]],[4,[1,2]],[5,[0,1,2]],[6,[0,1,2,3]],[7,[0,1,3]]],digest=require('crypto').createHash('sha256');
for(let [k0,J] of cases){
 let t=2,bs=Array.from({length:k0-1},(_,i)=>t*4**i),z=bs.reduce((x,y)=>x+y,0)-2*bs[1],q=bs.filter((_,i)=>i!==1).reduce((x,y)=>x+y,0);
 let W=[...bs,z,...J.map(i=>bs[i])].sort((a,b)=>a-b),S=del(W,z),B=[z,S],ds=[...new Set(W)].map(w=>[w,dleft(del(W,w),w)]);
 ck(ds.every(([w,d])=>d>=J.length)&&ds.find(([w])=>w===z)[1]===J.length,'degrees');
 let P=pointed(B),U=upper(W),F=new Map;
 for(const X of P.values()){let y=forget(X),k=nkey(y);if(!F.has(k))F.set(k,[y,[]]);F.get(k)[1].push(X)}
 ck(F.size===U.size&&[...F.keys()].every(k=>U.has(k)),'image');
 let stats=[];ck([...F.values()].every(([y,xs])=>xs.length<=2),'fiber cardinal');
 for(const [Y,fs] of [...F.values()].sort((a,b)=>lex(a[0],b[0]))){
  if(fs.length===1)continue;
  fs.sort((a,b)=>a[0]-b[0]||lex(a[1],b[1]));let [x,y]=fs.map(u=>u[0]),T=del(del(Y,x),y);
  for(const a of [x-q,y-q]){ck(a>=0,'negative extra');if(a)T.push(a)}
  let Dmax=[q,[q,...T].sort((a,b)=>a-b)];ck(P.has(pkey(Dmax))&&fs.every(Z=>refines(Dmax,Z)),'max state');
  let D=[...P.values()].filter(X=>fs.every(Z=>refines(X,Z)));
  ck(D.some(X=>pkey(X)===pkey(Dmax))&&D.every(X=>refines(X,Dmax)),'greatest state');
  stats.push([Y,[x,y],Dmax,D.length]);rcache.clear()
 }
 let values=new Map();
 for(const y of [...U.values()].sort((a,b)=>a.length-b.length||lex(a,b))){
   let k=nkey(y),v=1n;if(y.length!==1){v=0n;for(const u of upper(y).keys())if(u!==k){ck(values.has(u),'ordered proper upper');v-=values.get(u)}}
   values.set(k,v);cm.delete(k)
 }
 let v=values.get(nkey(W)),pred=(W.length%2?1n:-1n)*fact(W.length-1)/2n**BigInt(J.length);ck(v===pred,'formula');
 let row=[k0,J,W,ds,U.size,P.size,stats.length,Number(v),stats];
 digest.update(JSON.stringify(row)+'\n');console.log('CASE',k0,JSON.stringify(J),'W',JSON.stringify(W),'d',JSON.stringify(ds),'num/marked',U.size,P.size,'ambiguous',stats.length,'mu',v.toString());
 cm.clear();pc.clear();memo.clear();pmemo.clear();rcache.clear()
}
console.log('DIGEST',digest.digest('hex'));
