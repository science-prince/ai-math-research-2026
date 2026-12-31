// Exact independent matching enumeration by cycle-port assignments.
"use strict";
const assert=require("node:assert/strict"), start=Date.now();
const code=(u,v)=>[u,v].sort().join(":");
function edgesOn(c){return c.map((v,i)=>code(v,c[(i+1)%c.length]));}
function family(h) {
  const W="s0 s0a x0 s0b s1 x1 s2 s2a x2 s2b s3 x3".split(" ");
  const b=Array.from({length:h},(_,i)=>"b"+i);
  const d=Array.from({length:h},(_,i)=>"d"+i);
  const z=[W,b,d], V=z.flat(), C=z.flatMap(edgesOn);
  const F=h===3 ? ["x0:x1","x2:x3","b2:d2"].map(x=>code(...x.split(":"))) :
    [code("x0","b2"),code("x1","b3"),code("x2","d2"),code("x3","d3"),
     ...b.slice(4).map((u,i)=>code(u,d[i+4]))];
  const P=[...F,code("s0a","s0b"),code("s2a","s2b"),code("s0","b0"),code("s1","b1"),
             code("s2","d0"),code("s3","d1")];
  const Q=[...F,...["s0:s0a","s0b:s1","s2:s2a","s2b:s3","b0:b1","d0:d1"]
                  .map(x=>code(...x.split(":")))];
  return {z,V,C,P,Q,F,E:[...C,...P],S:new Set(["s0","s1","s2","s3"])};
}
const uv=e=>e.split(":");
const multiset=xs=>xs.slice().sort().join(",");
const perm=(Q,V)=>assert.equal(multiset(Q.flatMap(uv)),multiset(V));
const spatial=(V,E,S=new Set())=>{
  const parts=V.filter(x=>!S.has(x)).map(x=>new Set([x]));
  for(const e of E){const [v,w]=uv(e); if(S.has(v)||S.has(w))continue;
    const i=parts.findIndex(U=>U.has(v)),j=parts.findIndex(U=>U.has(w));
    if(i!==j){for(const x of parts[j])parts[i].add(x);parts.splice(j,1);}
  }
  return parts;
};
const cut=(E,U)=>E.filter(e=>{let [v,w]=uv(e);return U.has(v)!==U.has(w);});
function tights(h,G){
  const {z,E,P}=G, setP=new Set(P), T=new Map();
  function push(U) {
    if(U.length%2===0)return;
    const b=cut(E,new Set(U));
    if(b.reduce((w,e)=>w+(setP.has(e)?1:(h-1)/2),0)===h)T.set(multiset(b),b);
  }
  for(let s=0;s<8;s++)push(z.flatMap((v,i)=>s>>i&1?v:[]));
  for(let j=0;j<3;j++)for(let s=0;s<8;s++)if(!(s>>j&1)){
    const c=z[j], T0=z.flatMap((v,i)=>s>>i&1?v:[]);
    for(let from=0;from<c.length;from++)for(let len=1;len<c.length;len++){
      push([...T0,...Array.from({length:len},(_,i)=>c[(from+i)%c.length])]);
    }
  }
  return [...T.values()];
}
function enumerate(G){
  const {z,V,P}=G, L=[];
  for(let m=0;m<1<<P.length;m++){
    const picked=P.filter((_,i)=>m>>i&1), port=new Set(picked.flatMap(uv));
    let choices=[picked];
    for(const c of z){
      if(!choices.length)break;
      const i=c.findIndex(v=>port.has(v));
      if(i===-1){
        if(c.length%2){choices=[];break;}
        choices=choices.flatMap(q=>[0,1].map(t=>q.concat(edgesOn(c).filter((_,j)=>j%2===t))));
        continue;
      }
      const add=[];let window=[];
      for(let j=1;j<=c.length;j++){
        const v=c[(i+j)%c.length];
        if(port.has(v)){
          if(window.length%2){choices=[];break;}
          for(let k=0;k<window.length;k+=2)add.push(code(window[k],window[k+1]));
          window=[];
        }else window.push(v);
      }
      choices=choices.map(q=>q.concat(add));
    }
    for(const q of choices){perm(q,V);L.push([m,new Set(q)]);}
  }
  return L;
}
for(const h of [3,5,7,9,11,15,21,31]){
  const G=family(h),{V,C,P,Q,F,E,S}=G;
  assert.equal(new Set(V).size,2*h+12);
  assert.equal(new Set(E).size,3*V.length/2);
  for(const v of V)assert.equal(E.filter(e=>uv(e).includes(v)).length,3);
  perm(P,V);perm(Q,V);assert.equal(multiset(P.filter(e=>Q.includes(e))),multiset(F));
  for(const e of E)assert.equal(spatial(V,E.filter(x=>x!==e)).length,1);
  const H=E.filter(x=>!F.includes(x));
  assert.equal(spatial(V,H).length,1);
  assert.deepEqual(spatial(V,H,S).map(U=>U.size).sort((a,b)=>a-b),[1,1,3,3,h,h]);
  const parts=spatial(V,C),cuts=[];
  for(let m=0;m<1<<parts.length;m++){
    const U=new Set(parts.flatMap((U,j)=>m>>j&1?[...U]:[]));
    if(U.size%2)cuts.push(cut(E,U).length);
  }
  assert.deepEqual(cuts,[h,h,h,h]);
  if(h<=11){
    const L=enumerate(G), masks=[...new Set(L.map(([m])=>m))], f=P.reduce((m,x,i)=>F.includes(x)?m|(1<<i):m,0);
    assert.ok(masks.includes(f));assert.ok(!masks.some(m=>(m&f)===0));
    for(let i=0;i<P.length;i++)if(f>>i&1)assert.ok(masks.some(m=>(m&(f^(1<<i)))===0));
    const tc=tights(h,G);
    const f2=masks.filter(f=>!masks.some(m=>(m&f)===0));
    const bl=L.filter(([m])=>f2.includes(m)).length;
    const good=L.filter(([m,q])=>tc.every(c=>c.filter(e=>q.has(e)).length===1));
    assert.ok(good.length>0);
    assert.ok(good.every(([m])=>!f2.includes(m)));
    if(h===5){
      const pop=m=>(m.toString(2).match(/1/g)||[]).length;
      let below=0,eq=0;
      for(let m=0;m<1<<P.length;m++)if(pop(m)<=h){
        const fail=!masks.some(q=>(m&q)===0);
        if(pop(m)<h){assert.ok(!fail);below++;}else if(fail)eq++;
      }
      assert.equal(below,562);assert.equal(eq,6);
      console.log("all 562 subsets of P of size <5 avoidable; exactly 6 size-5 blockers");
    }
    console.log("h="+h+" n="+V.length+" P∩Q="+F.length+" perfect matchings="+L.length+
      " blocked Q="+bl+" tight cuts="+tc.length+", tight Q="+good.length+", all tight Q extend");
  }else console.log("h="+h+" n="+V.length+" P∩Q="+F.length+" connected deletion; exact cut and Tutte witness");
}
console.log("PASS; time="+(Date.now()-start)/1000+"s");
