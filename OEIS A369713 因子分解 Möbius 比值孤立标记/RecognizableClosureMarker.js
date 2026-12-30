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

function successors(X){const [w,S]=X;let r=new Map;for(let i=0;i<S.length;i++){let t=[w+S[i],S.filter((_,j)=>j!==i)];r.set(pkey(t),t);for(let j=i+1;j<S.length;j++){let t=[w,[...S.filter((_,h)=>h!==i&&h!==j),S[i]+S[j]].sort((a,b)=>a-b)];r.set(pkey(t),t)}}return r.values()}
function degree(W,w){let S=del(W,w),m=new Map([[0,0]]);for(const a of S){let t=new Map(m);for(const [b,h] of m)for(const c of [b+a,b-a])t.set(c,Math.min(t.get(c)??1e9,h+1));m=t}return m.has(w)?S.length-m.get(w):-1}
function* combinations(a,h,i=0,p=[]){if(!h){yield p;return}for(let j=i;j<=a.length-h;j++)yield* combinations(a,h-1,j+1,[...p,a[j]])}
function check(name,W,w,chi,expectedD){
 W=W.slice().sort((a,b)=>a-b);let S=del(W,w),bot=[w,S],botk=pkey(bot),P=pointed(bot),U=upper(W),F=new Map;
 for(const X of P.values()){let k=nkey(forget(X));if(!F.has(k))F.set(k,[]);F.get(k).push(X)}
 ck(F.size===U.size&&[...F.keys()].every(k=>U.has(k)),'numeric quotient');
 let cl=new Map;
 for(const [k,[z,T]] of P){let b=[[z,1],...T.map(t=>[t,0])],ids=chi.map(f=>b.flatMap(([v,e],i)=>f(v,e)?[i]:[]));ck(ids.every(l=>l.length===1),'recognition '+name+' '+k);
  let i=ids[0][0],j=ids[1][0];if(i===j){cl.set(k,P.get(k));continue}
  let C=[...b.filter((_,h)=>h!==i&&h!==j),[b[i][0]+b[j][0],b[i][1]+b[j][1]]],ZZ=C.find(t=>t[1])[0],TT=C.filter(t=>!t[1]).map(t=>t[0]).sort((a,b)=>a-b);cl.set(k,[ZZ,TT]);
 }
 ck(pkey(cl.get(botk))!==botk,'bottom nonclosed');
 let covers=0;
 for(const [k,X] of P){let cx=cl.get(k),ckey=pkey(cx),up=pointed(X);ck(up.has(ckey)&&pkey(cl.get(ckey))===ckey,'closure extent/idempotent');let uc=pointed(cx);for(const Z of successors(X)){ck(uc.has(pkey(cl.get(pkey(Z)))),'monotone');covers++}}
 let amb=[...F.values()].filter(a=>a.length>1),ideals=0,maxD=0,sumD=0;
 for(const A of amb){ck(A.every(Y=>pkey(cl.get(pkey(Y)))===pkey(Y)),'ambiguous target closed');
  for(let h=2;h<=A.length;h++)for(const I of combinations(A,h)){let keys=I.map(pkey),D=[...P.values()].filter(X=>keys.every(k=>pointed(X).has(k))),DS=new Set(D.map(pkey));ck(DS.has(botk)&&D.every(X=>DS.has(pkey(cl.get(pkey(X))))),'D preserved');
   let md=new Map;for(const X of D.sort((a,b)=>a[1].length-b[1].length)){let v=-1n,up=pointed(X);for(const [Y,y] of md)if(up.has(Y))v-=y;md.set(pkey(X),v)}ck(md.get(botk)===0n,'augmented D recurrence');ideals++;maxD=Math.max(maxD,D.length);sumD+=D.length;
 }}
 let expect=(S.length%2?-1n:1n)*fact(S.length)/mults(S).reduce((a,h)=>a*fact(h),1n);ck(pmu(bot)===expect&&mu(W)===expect,'exact Mobius');
 let deg=[...new Set(W)].map(v=>degree(W,v));if(expectedD!==undefined)ck(Math.min(...deg)>=expectedD&&degree(W,w)===expectedD,'degree');
 let out=[name,W,w,U.size,P.size,amb.length,Math.max(...[...F.values()].map(a=>a.length)),ideals,maxD,sumD,covers,Number(expect),deg];
 console.log(JSON.stringify(out));cm.clear();pc.clear();memo.clear();pmemo.clear();return out;
}
function radix(ms){let t=2,B=Math.max(...ms)+2,bs=ms.map((_,i)=>t*B**i),w=bs.reduce((a,b)=>a+b,0)-2*bs[1],W=[w,...bs.flatMap((b,i)=>Array(ms[i]).fill(b))],track=i=>(v,f)=>Math.floor((v-f*w)/t/B**i)%B===1,chi;
 if(ms[1]===1)chi=[(v,f)=>!!f,track(1)];else{let [i,j]=ms.flatMap((m,h)=>m===1&&h!==1?[h]:[]);chi=[track(i),track(j)]}
 return check('radix'+ms.join(','),W,w,chi,ms.reduce((a,b)=>a+b,0)-ms.length)
}
function prime(name,w,a,b,R){let B=32,track=i=>(v,f)=>Math.floor((v-f*w)/B**i)%B>0;return check(name,[w,a,b,...R],w,[track(0),track(1)])}
let records=[];
for(const ms of [[3,1,3],[5,1,1],[1,5,1],[2,1,4],[2,3,1,1],[2,1,2,2],[2,2,1,1]])records.push(radix(ms));
let p=1,q=32,r=1024,s=32768;
for(const [name,R] of [['repeat4',Array(4).fill(r)],['repeat6',Array(6).fill(r)],['powercollision',[r,2*r,3*r]],['repeatedcollision',[r,r,2*r,3*r]],['mixedcollision',[r,s,r+s,2*r+s]],['mixedcollision5',[r,s,r+s,2*r,2*s]]])records.push(prime(name,p+q,p,q,R));
records.push(prime('compositeAB1',p+q+r+s,p+r,q+s,[r,s,r+s,2*r]));
records.push(prime('compositeAB2',p+q+s,p+r,q+s,[r,r,2*r,3*r]));
console.log('TOTAL',records.length,'DIGEST',require('crypto').createHash('sha256').update(records.map(t=>JSON.stringify(t)+'\n').join('')).digest('hex'));
