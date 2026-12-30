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
function singleLeftover(S,w){
 let d=new Map([[w,0]]);
 for(const a of S){let e=new Map();let put=(k,v)=>{if(v>(e.get(k)??-1))e.set(k,v)};
 for(const [k,v] of d){put(k+a,v);put(k-a,v);put(k,v+1)}d=e}
 return (d.get(0)??-1)<2
}
function check(W,w){
 let N=W.reduce((a,b)=>a+b,0),S=del(W,w),R=sums(S),C=[...R].filter(x=>R.has(x-w)).sort((a,b)=>a-b);
 let bot=[w,S],P=pointed(bot),U=upper(W),F=new Map();
 for(const X of P.values()){let y=nkey(forget(X));if(!F.has(y))F.set(y,[]);F.get(y).push(X)}
 ck(F.size===U.size&&[...F.keys()].every(y=>U.has(y)),'images');
 let good=singleLeftover(S,w),noHigher=[...F.entries()].every(([y,xs])=>U.get(y).length<3||xs.length===1);
 ck(good===noHigher,'criterion '+W+';'+w);
 if(!good)return null;
 let amb=C.filter(q=>2*q<N).map(q=>[q,N-q]);
 ck(amb.length===[...F.values()].filter(xs=>xs.length>1).length,'ambiguity count');
 for(const [y,xs] of F){let lift=new Set();for(const X of xs)for(const Z of pointed(X).values())lift.add(nkey(forget(Z)));let UY=upper(U.get(y));ck(lift.size===UY.size&&[...lift].every(z=>UY.has(z)),'quotient order')}
 let correction=0n,Dstats=[];
 for(const [q,r] of amb){
  let c1=[q,[r]],c2=[r,[q]],cy=nkey([q,r]),a=pkey(c1),b=pkey(c2);
  ck(F.get(cy).length===2&&F.get(cy).some(x=>pkey(x)===a)&&F.get(cy).some(x=>pkey(x)===b),'lifts');
  let D=[...P.values()].filter(x=>pointed(x).has(a)&&pointed(x).has(b));
  let d=[q,[q,r-q].sort((a,b)=>a-b)],dk=pkey(d);
  ck(D.some(x=>pkey(x)===dk)&&D.every(x=>pointed(x).has(dk)),'greatest');
  let md=new Map;
  for(let x of D.sort((a,b)=>a[1].length-b[1].length)){let v=-1n;for(const [y,u] of md)if(pointed(x).has(y))v-=u;md.set(pkey(x),v)}
  let delta=md.get(pkey(bot));ck(delta===(W.length===3?-1n:0n),'D recurrence');
  correction+=delta;Dstats.push([q,r,D.length,Number(delta)])
 }
 let v=pmu(bot);ck(v===(S.length%2?-1n:1n)*fact(S.length)/mults(S).reduce((a,b)=>a*fact(b),1n),'lift mu');
 ck(mu(W)===v+correction,'numeric delta');
 return [N,W,w,C,U.size,P.size,Dstats,Number(v),Number(mu(W)),Number(correction)]
}
let count=[0,0,0,0,0,0,0,0],examples=[],multiple=[],digest=require('crypto').createHash('sha256');
for(let N=2;N<=20;N++){for(const W of parts(N)){
 count[0]++;let qual=[],hasUnique=false,hasSize2=false;
 for(const w of new Set(W)){
  let R=sums(del(W,w)),C=[...R].filter(x=>R.has(x-w));if(C.length<=1)hasUnique=true;if(C.length===2)hasSize2=true;
  let z=check(W,w);if(z){qual.push(z);count[1]++;if(C.length>2)count[6]++;digest.update(JSON.stringify(z)+'\n')}
 }
 if(qual.length){count[2]++;if(!hasUnique&&W.length-Math.max(...mults(W))>=3){count[3]++;if(N-2*Math.max(...W)>=4){count[4]++;examples.push(qual[0]);if(!hasSize2){count[5]++;multiple.push(qual[0])}}}if(!hasUnique&&!hasSize2)count[7]++}
}
cm.clear();pc.clear();memo.clear();pmemo.clear();}
console.log('COUNTS',JSON.stringify(count),'DIGEST',digest.digest('hex'));console.log('OUTSIDE_PRIOR',JSON.stringify(examples.slice(0,20)));console.log('OUTSIDE_PRIOR_AND_TWO_COLLISION_VALUES',JSON.stringify(multiple.slice(0,20)));
for(let k0=4;k0<=8;k0++){cm.clear();pc.clear();memo.clear();pmemo.clear();let bs=Array.from({length:k0-1},(_,i)=>2*4**i),z=bs.reduce((a,b)=>a+b,0)-2*bs[1],W=[...bs,z,bs[0]].sort((a,b)=>a-b),cert=check(W,z);ck(cert&&mu(W)===(k0%2?-1n:1n)*fact(k0)/2n,'family');console.log('DUPLICATED_PRIMITIVE',JSON.stringify(cert))}
