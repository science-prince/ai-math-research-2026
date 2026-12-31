/* Node.js >= 18; ordinary exact replay only, no Lean and no external input. */
"use strict";
const start = Date.now();
const eq=(truth,where)=>{if(!truth)throw new Error(where);};
function subsets(xs,k){
  if(k===0)return [[]];
  if(xs.length<k)return [];
  const [x,...ys]=xs;
  return subsets(ys,k-1).map(s=>[x,...s]).concat(subsets(ys,k));
}
function combinations(n,k){return subsets(Array.from({length:n},(_,i)=>i),k);}
function graphShape(n, ts, es){
  const td = Array(n).fill(0), pd = Array(n).fill(0);
  for(const t of ts) for(const v of t) td[v]++;
  for(const e of es) for(const v of e) pd[v]++;
  eq(td.every((d,v)=>d+pd[v]===3),"audit: wrong degree");
  if(!ts.length)return "no triples (even parity)";
  if(n===5 && ts.length===1){
    const T=new Set(ts[0]);
    eq(es.every(([v,w])=>T.has(v)!==T.has(w))&&es.length===6,"m5 K3,2");
    return "one triple; K3,2";
  }
  if(n===6&&ts.length===4){
    eq(td.every(d=>d===2),"m6 four-triple parity");
    return "four triples (dual even parity)";
  }
  if(n===6&&ts.length===2){
    const A=new Set(ts[0]), B=new Set(ts[1]);
    const I=ts[0].filter(v=>B.has(v));
    eq(I.length<=1,"m6 two triples linear");
    if(!I.length){
      eq(es.every(([v,w])=>A.has(v)!==A.has(w))&&pd.every(d=>d===2),"m6 disjoint");
      return "two disjoint triples; K3,3 minus matching";
    }
    const a=I[0], f=td.findIndex(d=>d===0);
    const E=(v,w)=>es.some(e=>e.includes(v)&&e.includes(w));
    const missing=ts[0].filter(v=>v!==a).flatMap(v=>ts[1].filter(w=>w!==a&&!E(v,w)).map(w=>[v,w]));
    eq(E(a,f)&&missing.length===1&&E(f,missing[0][0])&&E(f,missing[0][1]),"m6 intersecting");
    return "two intersecting triples; five-cycle and leaf";
  }
  throw new Error("new support type: "+JSON.stringify({n,ts,es}));
}
function auditIncidence(){
  const result={};
  for(let n=4;n<=6;++n){
    const allT=combinations(n,3), allE=combinations(n,2), dict={};
    // For fixed n, every possible labelled set of triple checks, then all pair
    // subsets of the required size.  No coordinate/field assumption is used.
    for(let t=(3*n)%2;t<=Math.floor(n*(n-1)/6);t+=2) for(const ts of subsets(allT,t)){
      const used=new Set(), td=Array(n).fill(0);
      let valid=true;
      for(const T of ts){
        for(const v of T) td[v]++;
        for(const [a,b] of subsets(T,2)){
          const key=a*n+b;
          if(used.has(key))valid=false;
          used.add(key);
        }
      }
      if(!valid||td.some(d=>d>3||3+d>=n))continue;
      const stock=allE.filter(([a,b])=>!used.has(a*n+b));
      const p=(3*n-3*t)/2;
      for(const es of subsets(stock,p)){
        const pd=Array(n).fill(0);
        for(const [a,b] of es){pd[a]++;pd[b]++;}
        if(!pd.every((d,v)=>d+td[v]===3))continue;
        const shape=graphShape(n,ts,es);
        dict[shape]=(dict[shape]||0)+1;
      }
    }
    result[n]=dict;
  }
  return result;
}
function arithmetic(m, modulus){
  const q=1<<m, sq=[], cube=[];
  const mul=(a,b)=>{
    let c=0;
    while(b){
      if(b&1)c^=a;
      b>>=1; a<<=1; if(a&q)a^=modulus;
    }
    return c;
  };
  for(let a=0;a<q;a++){sq[a]=mul(a,a);cube[a]=mul(a,sq[a]);}
  const inv=Array(q).fill(0);
  for(let a=1;a<q;a++){
    for(let b=1;b<q;b++) if(mul(a,b)===1){inv[a]=b;break;}
    eq(inv[a]!==0,"polynomial is reducible");
  }
  const lin=(a,u)=>sq[u]^mul(a,u), f=(a,z)=>cube[z]^mul(a,z)^cube[a];
  let pairs=0, discriminatingTriples=0, normalizedTriples=0, rootSums=0, coefficientCases=0;
  const neighbors=Array.from({length:q},()=>[]);
  // Build the base graph directly in the field, independently of all lift formulas.
  for(let x=1;x<q;x++) for(let y=1;y<q;y++)
    if(cube[x^y]===mul(x,y))neighbors[x].push(y);
  for(let a=1;a<q;a++)for(let b=a+1;b<q;b++){
    const s=cube[a],t=cube[b],x=mul(mul(a,b),a^b);
    if(s===t || !neighbors[s].includes(x) || !neighbors[t].includes(x))continue;
    const Z=sq[a]^mul(a,b)^sq[b];
    eq(cube[Z]===x&&f(a,Z)===0&&f(b,Z)===0,"lifted pair root");
    pairs++;
  }
  for(let a=1;a<q;a++)for(let b=a+1;b<q;b++)for(let c=b+1;c<q;c++){
    const s=cube[a],t=cube[b],u=cube[c];
    if(s===t||s===u||t===u)continue;
    const A=a^b^c,Q=mul(a,b)^mul(a,c)^mul(b,c),R=mul(mul(a,b),c),x=s^t^u;
    eq(x===(cube[A]^mul(A,Q)^R),"sum cube identity");
    const actual=neighbors[x]?.length===3&&neighbors[x].includes(s)&&neighbors[x].includes(t)&&neighbors[x].includes(u);
    if(actual){
      const weighted=mul(x^s,inv[a])^mul(x^t,inv[b])^mul(x^u,inv[c]);
      eq(weighted===(mul(mul(x,Q),inv[R])^sq[A]),"triple weight identity");
      if(weighted===0){
        eq(Q===sq[A]&&R===x&&A!==0,"normalized triple actual");
        discriminatingTriples++;
      }
    }
    if(Q!==sq[A]) continue;
    normalizedTriples++;
    eq(x===R&&A!==0,"normalized triple Vieta");
    for(const [h,i,j] of [[a,b,c],[b,a,c],[c,a,b]]){
      const p=mul(A,i),t0=mul(A,j),z=lin(h,A);
      eq(z===(sq[h]^mul(i,j)),"normalized triple lifted root expression");
      if(actual) eq(cube[z]===x&&f(h,z)===0,"normalized triple actual cubic root");
      eq((sq[h]^mul(h,j)^sq[j])===p && (sq[h]^mul(h,i)^sq[i])===t0,"normalized pair products");
      eq((p^t0)===z&& (mul(p,t0)^sq[z])===mul(cube[A],h),"three-root coefficient reduction");
      for(let U=0;U<q;U++){
        const T=lin(h,U),W=mul(U,U^A);
        eq((sq[T]^mul(z,T)^mul(1^cube[A],h)) ===
           (mul(W,sq[h])^mul(mul(A,W)^1^cube[A],h)^sq[W]),"disjoint quadratic");
        coefficientCases++;
      }
    }
  }
  for(let a=1;a<q;a++)for(let A=0;A<q;A++)for(let U=0;U<q;U++){
    eq((lin(a,A)===lin(a,U)) === (A===U || A===(U^a)),"linearized map fibres");
    if((sq[a]^lin(a,a^U))===0) eq(cube[U]===cube[a],"central root sum");
    rootSums++;
  }
  return {q,modulus,pairs,discriminatingTriples,normalizedTriples,rootSums,coefficientCases};
}
const ans={incidence:auditIncidence(),fields:[arithmetic(4,0x13),arithmetic(6,0x43),arithmetic(8,0x11b)],milliseconds:Date.now()-start};
globalThis.auditLine=JSON.stringify(ans,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
