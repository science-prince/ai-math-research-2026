
"use strict";
const assert=require("node:assert/strict");
const limit=Number(process.argv[2]||19);
const mode=process.argv[3]||"ap4";
assert(["ap4","five-patterns"].includes(mode));
const patterns=mode==="ap4"?[[1,2,3]]:[[1,2,3],[1,3,4],[1,4,5],[2,3,5],[1,5,6]];
if(!Number.isInteger(limit)||limit<9||limit>19)throw Error("limit");
const F=Array.from({length:25},(_,i)=>Array.from({length:8},(_,j)=>+(j<4?j<(i/5|0):j-4<i%5)));
const masks=F.map((_,i)=>(i>=5?(1<<(i-5)):0)|(i%5?(1<<(i-1)):0));
const all=(1<<25)-1, ord=Int8Array.from(F.map((_,i)=>9-(i/5|0)-i%5));
const bit=n=>31-Math.clz32(n&-n);
const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){const t=b;b=a%b;a=t;}return a;};
function safe(a){if(!Number.isSafeInteger(a))throw Error("unsafe exact integer");return a;}
function normalize(r){let g=0;for(const n of r)g=gcd(g,n);if(g){if(r.find(n=>n)<0)g=-g;for(let i=0;i<8;i++)r[i]/=g;}return r;}
function rej(r,q,j){const d=gcd(r[j],q[j]),a=q[j]/d,b=r[j]/d;return normalize(r.map((x,k)=>safe(safe(a*x)-safe(b*q[k]))));}
function add(B,r){
  r=normalize(r);
  for(let i=0;i<8;i++)if(r[i]){
    if(B[i]){r=rej(r,B[i],i);continue;}
    for(let j=i+1;j<8;j++)if(B[j]&&r[j])r=rej(r,B[j],j);
    const C=B.slice();C[i]=r;for(let j=0;j<i;j++)if(C[j]?.[i])C[j]=rej(C[j],r,i);
    return C;
  }
  return B;
}
const baseKey=B=>B.map(r=>r?r.join(","):"").join(";");
function project(B){
  const free=Array.from({length:8},(_,i)=>i).filter(i=>!B[i]);
  let sc=1;for(let i=0;i<8;i++)if(B[i])sc=safe(sc*(B[i][i]/gcd(sc,B[i][i])));
  let g=F.map((v,k)=>free.map(j=>{
    let x=sc*v[j];for(let i=0;i<8;i++)if(B[i]&&v[i])x=safe(x-safe(sc/B[i][i]*B[i][j]));return x;
  }));
  const bad=B.some((r,i)=>r&&free.every(j=>r[j]>=0));
  if(bad)return null;
  const M=Math.max(1,...g.flat().map(Math.abs));
  const radix=(mode==="ap4"?6:12)*M+1;
  const num=Number.isSafeInteger((mode==="ap4"?12:24)*M*radix**Math.max(0,free.length-1));
  const pack=r=>r.reduce((a,x)=>a*radix+x,0);
  const rep=new Map(),key=num?g.map(pack):g.map(r=>r.join(","));
  if(new Set(key).size!==new Set(g.map(r=>r.join(","))).size)throw Error("key collision");
  for(let i=0;i<25;i++){if(!rep.has(key[i]))rep.set(key[i],i);}
  for(let i=0;i<25;i++){
    if(i<20 && !g[i+5].some((x,j)=>x>g[i][j]))return null;
    if(i%5<4 && !g[i+1].some((x,j)=>x>g[i][j]))return null;
  }
  return {B,g,key,rep,num,classes:rep.size,seen:null};
}
const cache=new Map();let closureJumps=0,attempted=0;
function prepare(B){
  const kb=baseKey(B);
  if(cache.has(kb))return cache.get(kb);
  ++attempted;
  let p=project(B);
  if(p){
    outer:for(const i of p.rep.values())for(const j of p.rep.values())if(i!==j){
      const x=p.g[i],y=p.g[j],xi=p.key[i],yi=p.key[j];
      const at=(q,h)=>{
        if(p.num)return ((q-h)*xi+h*yi)/q;
        const v=x.map((t,d)=>safe(safe((q-h)*t)+safe(h*y[d]))/q);
        return v.every(Number.isSafeInteger)?v.join(","):null;
      };
      if(patterns.some(([q,r,s])=>p.rep.has(at(q,r))&&p.rep.has(at(q,s)))){
        const C=add(B,F[i].map((t,d)=>t-F[j][d]));
        if(C===B)throw Error("AP4 step already zero");
        ++closureJumps;
        p=prepare(C);break outer;
      }
    }
  }
  cache.set(kb,p);return p;
}
const down=new Map(),vis=Array(26).fill(0), rejs=[0,0,0,0], leaves={},terminal=new Map();
function frontier(seen){
  if(down.has(seen))return down.get(seen);
  let can=0,h=0;
  for(let rem=all^seen;rem;rem&=rem-1){
     const k=bit(rem);
     if((masks[k]&seen)===masks[k])can|=1<<k;
     h=Math.max(h,ord[k]);
  }
  const o={can,h};down.set(seen,o);return o;
}
let marks=[];
function dfs(seen,p){
  const d=marks.length;
  if(!p.seen)p.seen=new Set;
  if(p.seen.has(seen))return;
  p.seen.add(seen);vis[d]++;
  if(seen===all){
    if(d!==p.classes)throw Error("classes");
    leaves[d]=(leaves[d]||0)+1;
    const k=baseKey(p.B);
    assert(!terminal.has(k));
    terminal.set(k,{B:p.B,g:p.g,level:d});
    return;
  }
  let {can,h}=frontier(seen);
  if(d+h>limit)return;
  let must=0;
  if(d+h===limit)for(let q=can;q;q&=q-1){const k=bit(q);if(ord[k]===h)must|=1<<k;}
  const used=marks.map(ms=>bit(ms));
  for(let take=can;take;take=(take-1)&can){
    if((must&take)!==must)continue;
    if(d===1&&take===32)continue;  // transpose
    const f=bit(take);let B=p.B,pq=p;
    for(let q=take&(take-1);q;q&=q-1){const k=bit(q);B=add(B,F[k].map((x,j)=>x-F[f][j]));}
    if(B!==p.B){
      pq=prepare(B);
      if(!pq){rejs[0]++;continue;}
      // Every distinct rank already assigned has a different value.
      if(new Set(used.map(k=>pq.key[k])).size!==d){rejs[1]++;continue;}
      // No formal equality class may straddle existing ranks or split between past and future.
      const ukey=new Set(used.map(k=>pq.key[k]));
      let lost=false;
      for(let q=all^seen;q;q&=q-1)if(ukey.has(pq.key[bit(q)])){lost=true;break;}
      if(lost){rejs[1]++;continue;}
    }
    let good=true;
    for(let q=(all^seen)^take;q;q&=q-1)if(pq.key[bit(q)]===pq.key[f]){good=false;break;}
    if(!good){rejs[3]++;continue;}
    marks.push(take);dfs(seen|take,pq);marks.pop();
  }
}
const start=prepare(Array(8).fill(null));if(!start)throw Error("start");
dfs(0,start);

const addv=(x,y)=>x.map((t,i)=>safe(t+y[i]));
const subv=(x,y)=>x.map((t,i)=>safe(t-y[i]));
const mul=(a,x)=>x.map(t=>safe(a*t));
const key=x=>x.join(",");
const eq=(x,y)=>key(x)===key(y);
const perm=L=>L.length===0?[[]]:L.flatMap((a,i)=>perm(L.filter((_,j)=>i!==j)).map(p=>[a,...p]));
const perms=perm([0,1,2,3]);
const det=m=>safe(m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])
                 -m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
                 +m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]));
const inv=(M,k)=>(M[k]=(M[k]||0)+1);
const levelStats={};const shapes16={},c17={};
function translations(A,B) {
  const diffs=new Map();
  for(let i=0;i<5;i++)for(let j=0;j<5;j++){
    const D=subv(A[i],B[j]),k=key(D);
    if(!diffs.has(k))diffs.set(k,{D,I:[],J:[]});
    diffs.get(k).I.push(i);diffs.get(k).J.push(j);
  }
  return [...diffs.values()];
}
function knownSupport(A,B){return new Set(A.flatMap(a=>B.map(b=>key(addv(a,b)))));}
function halfGrid(x,d,e) {
  const l=[];
  for(let i=0;i<=2;i++)for(let j=0;j<=2;j++)l.push(key(addv(addv(mul(2,x),mul(i,d)),mul(j,e))));
  assert.equal(new Set(l).size,9);
  return l;
}
function positiveLiteral(x,k,sh){
  // Base sufficiently large that no projection coincidence, shift frequency
  // or forbidden progression is introduced by scalarization.
  const F=BigInt(1+12*Math.max(1,...x.g.flat().map(Math.abs)));
  const ev=v=>v.reduce((a,b)=>a*F+BigInt(b),0n);
  const A=Array.from({length:5},(_,i)=>ev(x.g[5*i]));
  const B=x.g.slice(0,5).map(ev);
  const S=new Set(A.flatMap(a=>B.map(b=>a+b)));
  assert.equal(new Set(A).size,5);assert.equal(new Set(B).size,5);
  assert.equal(S.size,k);
  const f=new Map;
  for(const a of A)for(const b of B)f.set(a-b,(f.get(a-b)||0)+1);
  assert.equal(Math.max(...f.values()),sh);
  for(const a of S)for(const b of S)if(a!==b){
    assert(!patterns.some(([q,r,s])=>{
      const v=a*BigInt(q)+(b-a)*BigInt(r),w=a*BigInt(q)+(b-a)*BigInt(s),Q=BigInt(q);
      return v%Q===0n&&w%Q===0n&&S.has(v/Q)&&S.has(w/Q);
    }));
  }
}
function someEight(S) {
  const su=[...new Map(S.map(r=>[key(r),r])).values()];
  const doubled=new Set(su.map(x=>key(mul(2,x)))), mids=new Map;
  for(let i=0;i<su.length;i++)for(let j=0;j<i;j++){
    const c=addv(su[i],su[j]),k=key(c);
    if(!mids.has(k))mids.set(k,{c,D:[]});
    mids.get(k).D.push(subv(su[i],su[j]));
  }
  let max=0;
  for(const {c,D} of mids.values())if(D.length>=3)
    for(let i=0;i<D.length;i++)for(let j=0;j<i;j++){
      const a=D[i],b=D[j];
      for(const [d,e] of [[a,b],[a,addv(b,a)],[a,subv(b,a)],[b,addv(a,b)],[b,subv(a,b)]]){
        const vals=new Set;
        for(const x of [-1,0,1])for(const y of [-1,0,1])
          vals.add(key(addv(c,addv(mul(x,d),mul(y,e)))));
        if(vals.size!==9)continue;
        max=Math.max(max,[...vals].filter(t=>doubled.has(t)).length);
        if(max===9)return max;
      }
    }
  return max;
}
function matching(A,B,entry){
  const {D,I,J}=entry, P=I.map(i=>A[i]);
  const a=A.find((_,i)=>!I.includes(i)), b=addv(B.find((_,j)=>!J.includes(j)),D);
  const S=knownSupport(A,B.map(v=>addv(v,D)));
  return {P,a,b,S};
}
function check16(A,B,mat){
  assert.equal(mat.length,1);
  const {P,a,b,S}=matching(A,B,mat[0]);
  const labels=new Set, indep=P[0].length===3&&det(P.slice(1).map(y=>subv(y,P[0])))!==0;
  for(const h of perms){
    const [p,q,r,s]=h.map(j=>P[j]);
    if(eq(addv(p,s),addv(q,r))&&[subv(q,p),subv(r,p),subv(p,q),subv(p,r)].some(v=>eq(v,subv(a,b)))){
      assert(!indep);
      assert(halfGrid(p,subv(q,p),subv(r,p)).every(k=>S.has(k)));
      labels.add("rectangular");
    }
    for(const [u,v] of [[a,b],[b,a]])if(eq(u,subv(addv(r,s),p))){
      for(const [name,target,first,second,common] of [
        ["I",subv(addv(q,s),p),[p,r,s],[p,q,s],[p,s]],
        ["II",subv(addv(p,q),r),[p,r,s],[r,p,q],[p,r]]
      ])if(eq(v,target)){
        assert(indep);
        const each=(p,q,r)=>halfGrid(p,subv(q,p),subv(r,p)).slice(0,-1);
        const f=each(...first),g=each(...second);
        assert([...f,...g].every(k=>S.has(k)));
        const want=[key(mul(2,common[0])),key(addv(...common)),key(mul(2,common[1]))].sort();
        assert.deepEqual(f.filter(k=>g.includes(k)).sort(),want);
        labels.add(name);
      }
    }
  }
  assert.equal(labels.size,1);
  return [...labels][0];
}
function checkMidpoint(A,B,mat){
  for(const e of mat){
    const {P,a,b,S}=matching(A,B,e);
    const doubled=new Set([...S].map(k=>key(k.split(",").map(Number).map(n=>2*n))));
    for(const h of perms){
      const [p,q,r,s]=h.map(j=>P[j]);
      const C=addv(r,s),X=addv(p,q),t=subv(q,p),z=subv(r,s);
      if(!eq(addv(a,b),C)||!(eq(subv(a,b),t)||eq(subv(b,a),t)))continue;
      const c2=mul(2,C),m2=addv(C,X),u2=addv(z,t),v2=subv(z,t);
      assert(!eq(c2,m2));
      for(const [center,step] of [[m2,subv(u2,v2)],[c2,addv(u2,v2)]]){
        const k=[key(center),...[u2,v2,step].flatMap(d=>[key(addv(center,d)),key(subv(center,d))])];
        assert.equal(new Set(k).size,7);assert(k.every(w=>doubled.has(w)));
      }
      return true;
    }
  }
  return false;
}
for(const x of terminal.values()){
  const A=Array.from({length:5},(_,i)=>x.g[5*i]),B=x.g.slice(0,5);
  const t=translations(A,B),sh=Math.max(...t.map(e=>e.I.length)),rank=x.B.filter(Boolean).length;
  const k=x.level, mat=t.filter(e=>e.I.length===4);
  inv(levelStats[k]??(levelStats[k]={}),rank+"/"+sh);
  positiveLiteral(x,k,sh);
  if(k===16)inv(shapes16,check16(A,B,mat));
  if(k===17){
    const gain=someEight(x.g);
    if(gain>=8)inv(c17,gain);
    else{
      assert(checkMidpoint(A,B,mat));
      inv(c17,"midpoint");
    }
  }
}
const expected={
  14:{"5/5":5},15:{"4/5":1},16:{"5/4":121},
  17:{"5/4":551,"5/3":496},
  18:{"4/4":378,"5/3":2469,"6/3":78},
  19:{"3/4":22,"4/3":1767,"5/3":8321,"6/2":504,"5/2":1327}
};
if(mode==="ap4"){
  for(let k=9;k<=limit;k++)assert.deepEqual(levelStats[k]??{},expected[k]??{});
}
if(limit>=16)assert.deepEqual(shapes16,{I:52,II:44,rectangular:25});
if(limit>=17)assert.deepEqual(c17,{8:924,9:92,midpoint:31});
console.log(JSON.stringify({mode,limit,states:vis,pruned:rejs,terminalValues:leaves,
rankAndMaxOverlap:levelStats,shape16:shapes16,magic17:c17,
exactSpacesScanned:attempted,forcedSteps:closureJumps,literalReplays:terminal.size}));
