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

function check(name,S,w){
 S=S.slice().sort((a,b)=>a-b);let W=[...S,w].sort((a,b)=>a-b),bot=[w,S],P=pointed(bot),U=upper(W),F=new Map;
 let R=new Map;for(let mask=0;mask<2**S.length;mask++){let z=S.reduce((s,v,i)=>s+((mask>>i&1)?v:0),0);ck(!R.has(z),'S unique');R.set(z,mask)}
 let tag=1<<S.length,B=Array.from({length:W.length},(_,i)=>1<<i),key=nkey;
 const partition=X=>[tag|R.get(X[0]-w),...X[1].map(v=>R.get(v))].sort((a,b)=>a-b);
 const val=q=>S.reduce((s,v,i)=>s+((q>>i&1)?v:0),0);
 function state(A){let z=A.find(q=>q&tag);return [w+val(z),A.filter(q=>!(q&tag)).map(val).sort((a,b)=>a-b)]}
 let part=new Map([...P].map(([k,X])=>[k,partition(X)]));
 ck(new Set([...part.values()].map(key)).size===P.size,'iso injection');
 const choose=(n,k)=>Number(fact(n)/fact(k)/fact(n-k));let bell=[1];for(let n=0;n<W.length;n++)bell.push(bell.reduce((s,v,j)=>s+v*choose(n,j),0));
 ck(P.size===bell[W.length],'Bell count');
 for(const [k,A] of part){let X=P.get(k);ck(pkey(state(A))===k,'inverse');for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){let C=[...A.filter((_,h)=>h!==i&&h!==j),A[i]|A[j]].sort((a,b)=>a-b);ck(pointed(X).has(pkey(state(C))),'cover');}let y=nkey(forget(X));if(!F.has(y))F.set(y,[]);F.get(y).push(X)}
 ck(F.size===U.size&&[...F].every(([k,a])=>U.has(k)&&a.length<=2),'fiber cap');
 let amb=0,trivial=[],maxD=0,pairs=[];for(let i=0;i<W.length;i++)for(let j=i+1;j<W.length;j++)pairs.push([i,j]);
 for(const [y,L] of F){if(L.length<2)continue;amb++;let [A,C]=L.map(x=>part.get(pkey(x))),meet=A.flatMap(a=>C.map(c=>a&c).filter(Boolean)).sort((a,b)=>a-b),x=state(meet),xk=pkey(x),lk=L.map(pkey),D=[...P.values()].filter(Z=>lk.every(t=>pointed(Z).has(t)));
  ck(D.some(Z=>pkey(Z)===xk)&&D.every(Z=>pointed(Z).has(xk)),'greatest');
  maxD=Math.max(maxD,D.length);let md=new Map;
  for(const Z of D.sort((a,b)=>a[1].length-b[1].length)){let v=-1n,up=pointed(Z);for(const [t,h] of md)if(up.has(t))v-=h;md.set(pkey(Z),v)}ck(md.get(pkey(bot))===(key(meet)===key(B)?-1n:0n),'eta');
  if(key(meet)===key(B))trivial.push(y);
  pairs=pairs.filter(([i,j])=>meet.some(h=>(h>>i&1)&&(h>>j&1)));
 }
 let pred=new Set;
 if(S.includes(w)){let A=del(S,w);for(let i=0;i<A.length;i++){let a=A[i];pred.add(nkey([...A.filter((_,h)=>h!==i),w,w+a].sort((a,b)=>a-b)));for(let j=i+1;j<A.length;j++)pred.add(nkey([...A.filter((_,h)=>h!==i&&h!==j),w+a,w+A[j]].sort((a,b)=>a-b)))}}
 ck(pred.size===trivial.length&&trivial.every(y=>pred.has(y)),'trivial meet classification');
 let v=(S.length%2?-1n:1n)*fact(S.length),exp=S.includes(w)&&W.length>=3?v/2n:v;ck(pmu(bot)===v&&mu(W)===exp&&mu(W)===v+trivial.reduce((s,y)=>s+mu(U.get(y)),0n),'mu');
 let out=[name,W,w,U.size,P.size,amb,trivial.length,maxD,Number(exp),pairs];console.log(JSON.stringify(out));cm.clear();pc.clear();memo.clear();pmemo.clear();return out;
}
let cases=[];
for(const [m,z] of [[3,3],[4,7],[5,7],[6,7],[6,19],[7,15],[3,1],[3,2],[4,4],[5,8],[6,16]])cases.push(['binary'+m+':'+z,Array.from({length:m},(_,i)=>2**i),z]);
cases.push(['rootBeyondAllClosure',[1,2,4,8,16],11],['nonSuper1',[2,3,4],5],['nonSuper2',[2,3,4],2],['nonSuper3',[2,3,4,8],6],['single',[1],1],['distinctTwo',[1],3],['mixedPrime',[1,32,1024,32768],33],['mixedRepeated',[1,32,1024,32768],32]);
let records=cases.map(([n,S,w])=>check(n,S,w));
console.log('TOTAL',records.length,'DIGEST',require('crypto').createHash('sha256').update(records.map(t=>JSON.stringify(t)+'\n').join('')).digest('hex'));
function labeled(W){let bot=Array.from({length:W.length},(_,i)=>1<<i),seen=new Map;
 function walk(P){let k=nkey(P);if(seen.has(k))return;seen.set(k,P);for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)walk([...P.filter((_,h)=>h!==i&&h!==j),P[i]|P[j]].sort((a,b)=>a-b))}
 walk(bot);return seen.values();
}
function allMarker(W){let A=[...labeled(W)],val=q=>W.reduce((s,v,i)=>s+((q>>i&1)?v:0),0),F=new Map;
 for(const P of A){let y=nkey(P.map(val).sort((a,b)=>a-b));if(!F.has(y))F.set(y,[]);F.get(y).push(P)}
 let pairs=[];for(let i=0;i<W.length;i++)for(let j=i+1;j<W.length;j++)pairs.push([i,j]);
 let out=[];
 for(let i=0;i<W.length;i++){let w=W[i],p=pairs.slice(),amb=0;
  for(const [y,L] of F){let marks=new Set(L.map(P=>val(P.find(q=>q>>i&1))));if(marks.size<2)continue;amb++;for(const P of L)p=p.filter(([a,b])=>P.some(q=>(q>>a&1)&&(q>>b&1)))}
  let S=W.filter((_,h)=>h!==i),d=new Map([[0,0]]);for(let a of S){let e=new Map(d);for(let [b,h] of d)for(let c of [b+a,b-a])e.set(c,Math.min(e.get(c)??1e9,h+1));d=e}
  out.push([w,amb,d.has(w)?S.length-d.get(w):-1,p])
 }
 console.log('ALL_MARKER',JSON.stringify([W,A.length,F.size,out]));ck(out.every(([w,a,d,p])=>!p.length&&d===2),'all beyond closure');
}
allMarker([1,2,4,8,11,16]);
