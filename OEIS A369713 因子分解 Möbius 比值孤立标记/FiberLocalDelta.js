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

function* vectors(m,i=0,p=[],sgn=false){if(i===m.length){yield p;return}for(let v=sgn?-m[i]:0;v<=m[i];v++)yield* vectors(m,i+1,[...p,v],sgn)}
function candidates(W,w){let S=del(W,w),A=[...new Set(S)],m=A.map(a=>S.filter(b=>a===b).length),D=new Map,rel=new Set;
 for(const c of vectors(m)){let z=A.reduce((s,a,i)=>s+a*c[i],0);ck(!D.has(z),'injective');D.set(z,c)}
 for(const c of vectors(m,0,[],true)){if(A.reduce((s,a,i)=>s+a*c[i],0)!==w)continue;let neg=m.flatMap((h,i)=>h===1&&c[i]<0?[i]:[]),pos=m.flatMap((h,i)=>h===1&&c[i]>0?[i]:[]);ck(neg.length||pos.length>=2,'relation cover');rel.add(nkey(c))}
 return [S,A,m,D,rel];
}
function* comb(a,h,i=0,p=[]){if(!h){yield p;return}for(let j=i;j<=a.length-h;j++)yield* comb(a,h-1,j+1,[...p,a[j]])}
function check(name,W,w){
 W=W.slice().sort((a,b)=>a-b);let [S,A,m,D,rel]=candidates(W,w),bot=[w,S],bk=pkey(bot),P=pointed(bot),U=upper(W),F=new Map;
 for(const X of P.values()){let y=nkey(forget(X));if(!F.has(y))F.set(y,[]);F.get(y).push(X)}
 ck(F.size===U.size&&[...F.keys()].every(y=>U.has(y)),'forget');
 function closure(X,chi){let [z,T]=X,B=[[z,1],...T.map(t=>[t,0])],idx=chi.map(g=>B.flatMap(([v,f],i)=>g(v,f)?[i]:[]));ck(idx.every(l=>l.length===1),'recognize');let i=idx[0][0],j=idx[1][0];if(i===j)return X;let C=[...B.filter((_,h)=>h!==i&&h!==j),[B[i][0]+B[j][0],B[i][1]+B[j][1]]];return [C.find(t=>t[1])[0],C.filter(t=>!t[1]).map(t=>t[0]).sort((a,b)=>a-b)]}
 let track=i=>(v,f)=>D.get(v-f*w)[i]===1,types=new Map,amb=0,maxF=0,ideals=0,sumD=0,maxD=0,checks=0;
 for(const [ky,L] of F){if(L.length<2)continue;amb++;maxF=Math.max(maxF,L.length);let Y=U.get(ky),delta=m.map((h,i)=>Y.reduce((a,v)=>a+D.get(v)[i],0)-h),dk=nkey(delta);ck(rel.has(dk),'delta relation');
  for(const [v,T] of L)ck(nkey(D.get(v).map((x,i)=>x-D.get(v-w)[i]))===dk,'delta invariance');
  let neg=m.flatMap((h,i)=>h===1&&delta[i]<0?[i]:[]),pos=m.flatMap((h,i)=>h===1&&delta[i]>0?[i]:[]),pair,chi;
  if(neg.length){pair=[-1,neg[0]];chi=[(v,f)=>!!f,track(neg[0])]}else{pair=pos.slice(0,2);ck(pair.length===2,'pos2');chi=pair.map(track)}types.set(nkey(pair),pair);
  ck(L.every(X=>pkey(closure(X,chi))===pkey(X)),'closed targets');
  for(let h=2;h<=L.length;h++)for(const I of comb(L,h)){let keys=I.map(pkey),C=[...P.values()].filter(X=>keys.every(k=>pointed(X).has(k))),CS=new Set(C.map(pkey)),cl=new Map(C.map(X=>[pkey(X),closure(X,chi)]));ck(pkey(cl.get(bk))!==bk,'bottom');
   for(const X of C){let cx=cl.get(pkey(X)),ckey=pkey(cx),up=pointed(X),uc=pointed(cx);ck(CS.has(ckey)&&up.has(ckey)&&pkey(cl.get(ckey))===ckey,'closure');
    for(const [zk,Z] of up)if(CS.has(zk)){ck(uc.has(pkey(cl.get(zk))),'monotonic');checks++}}
   let md=new Map;for(const X of C.sort((a,b)=>a[1].length-b[1].length)){let v=-1n,up=pointed(X);for(const [k,t] of md)if(up.has(k))v-=t;md.set(pkey(X),v)}ck(md.get(bk)===0n,'eta');ideals++;sumD+=C.length;maxD=Math.max(maxD,C.length);
  }
 }
 let v=(S.length%2?-1n:1n)*fact(S.length)/m.reduce((a,h)=>a*fact(h),1n);ck(pmu(bot)===v&&mu(W)===v,'actual mu');
 let out=[name,W,w,U.size,P.size,rel.size,amb,maxF,ideals,maxD,sumD,checks,[...types.values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]),Number(v)];console.log(JSON.stringify(out));cm.clear();pc.clear();memo.clear();pmemo.clear();return out;
}
let cases=[['rootCoreRepeat2',[1,2,4,8,11,16,43,43],11],['rootCoreRepeat3',[1,2,4,8,11,16,43,43,43],11],['binary7repeat3',[1,2,4,7,8,30,30,30],7],['binary3repeat4',[1,2,3,4,12,12,12,12],3],['mixedTypes',[1,32,33,1024,1024,32768,32768],33]];
let records=cases.map(z=>check(...z));console.log('TOTAL',records.length,'DIGEST',require('crypto').createHash('sha256').update(records.map(t=>JSON.stringify(t)+'\n').join('')).digest('hex'));
