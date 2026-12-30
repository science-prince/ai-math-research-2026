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
function lex(a,b){for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length}
function pcmp(a,b){return a[0]-b[0]||lex(a[1],b[1])}
function* comb(xs,r,start=0,cur=[]){if(r===0){yield cur;return}for(let i=start;i<=xs.length-r;i++)yield*comb(xs,r-1,i+1,[...cur,xs[i]])}
function checkGeneral(W,w){
 let S=del(W,w),B=[w,S],P=pointed(B),F=new Map();
 for(const X of P.values()){let y=forget(X),k=nkey(y);if(!F.has(k))F.set(k,[y,[]]);F.get(k)[1].push(X)}
 let U=upper(W);ck(F.size===U.size&&[...F.keys()].every(k=>U.has(k)),'image');
 let acc=new Map([...P.keys()].map(x=>[x,0n])),stats=[];
 for(const [Y,fs0] of [...F.values()].sort((a,b)=>lex(a[0],b[0]))){
  let fs=fs0.sort(pcmp);if(fs.length<2)continue;
  for(let r=2;r<=fs.length;r++)for(const I of comb(fs,r)){
   let ks=I.map(pkey),D=[...P.values()].filter(X=>ks.every(k=>pointed(X).has(k)));
   ck(D.some(X=>pkey(X)===pkey(B)),'bottom');
   let f=new Map(),maximal=[];
   for(const X of D.sort((a,b)=>a[1].length-b[1].length)){
    let u=0n,c=0;for(const [k,v] of f)if(pointed(X).has(k)){u+=v;c++}
    if(!c)maximal.push(X);
    let fv=-1n-u,k=pkey(X);f.set(k,fv);acc.set(k,acc.get(k)-mu(Y)*(r%2?-1n:1n)*fv);
   }
   ck(maximal.length>0,'maximal');
   let M=Math.max(...maximal.map(x=>x[1].length+1));ck(M<=Y.length**r,'generator bound');
   stats.push([Y,I.map(x=>x[0]),D.length,M,Number(f.get(pkey(B)))])
  }
 }
 for(const [k,X] of P)ck(acc.get(k)===mu(forget(X))-pmu(X),'correction');
 let delta=[...P.values()].sort(pcmp).map(X=>[X[0],X[1],Number(acc.get(pkey(X)))]);
 return [W,w,P.size,F.size,stats,delta]
}
let cases=[];for(let N=1;N<=12;N++)cases.push(...parts(N));cases.push(...[[1,32,33,2,64],[1,1,32,32,33],[1,1,2,32,64,33],[1,32,2,64,33,34]].map(x=>x.sort((a,b)=>a-b)));
let ct=[0,0,0,0,0,0],digest=require('crypto').createHash('sha256');
for(const W of cases){ct[0]++;for(const w of new Set(W)){let z=checkGeneral(W,w);ct[1]++;ct[2]+=z[2];ct[3]+=z[4].length;ct[4]+=z[5].filter(x=>x[2]!==0).length;ct[5]=Math.max(ct[5],...z[4].map(s=>s[3]),0);digest.update(JSON.stringify(z)+'\n')}}
console.log('DEFECT',JSON.stringify(ct),'digest',digest.digest('hex'));
