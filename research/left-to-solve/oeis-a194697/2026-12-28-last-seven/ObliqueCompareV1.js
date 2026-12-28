/* Exact integer replay of OMA narrow D-toothpick dynamics.
 * No floating-point geometry, no numerical scoring. Physical stage 1 has
 * the edge (0,0)--(1,1). Each stored center has a full orientation; only
 * opposite diagonal edges can share an otherwise distinct center.
 */
function check(limit, full = false, inspect = null) {
  const stride = limit + 3, cstride = 2 * stride;
  const center = new Uint8Array(cstride * cstride);
  const degree = new Uint8Array(stride * stride);
  const incoming = new Uint8Array(stride * stride);
  const touched = [];
  const encode = (x,y) => x*stride+y;
  const midid = (x,y,dx,dy) => (2*x+dx)*cstride+2*y+dy;
  const code = (dx,dy) => dx===0 ? 1 : dy===0 ? 2 : dx===dy ? 3 : 4;
  const active = (x,y) => x+y!==0 && x<=2*y && y<=2*x;
  const verify = (predicate,label) => { if (!predicate) throw Error(label); };
  const inc = (p, dx,dy) => {
    if (degree[p] === 0) {
      touched.push(p);
      incoming[p] = (dx+1)*3+dy+1;
    }
    ++degree[p];
  };
  const add = (x,y,dx,dy) => {
    const mid = midid(x,y,dx,dy);
    verify(center[mid]===0,"duplicate midpoint on insertion");
    center[mid] = code(dx,dy);
    const p = encode(x,y), q = encode(x+dx,y+dy);
    inc(p,-dx,-dy); inc(q,dx,dy);
    return q;
  };
  add(0,0,1,1);
  let latest = [encode(1,1)];
  const report = [];
  let emptyPairs = 0;
  for(let t=1;t<=limit;++t) {
    const mx = Math.floor((3*t+1)/2);
    const proposals = new Map(), src = new Map(), lower = new Map();
    let singletonCount = 0;
    const isPower = (t & (t-1)) === 0;
    for(const p of (full?touched:latest)) {
      const x = Math.floor(p/stride), y = p%stride;
      if(!active(x,y)||degree[p]!==1)continue;
      ++singletonCount;
      const a = Math.floor(incoming[p]/3)-1, b = incoming[p]%3-1;
      const moves = a===0 ? [[-1,b],[1,b]] :
        b===0 ? [[a,-1],[a,1]] : [[a,0],[0,b]];
      for(const [dx,dy] of moves) {
        const mid = midid(x,y,dx,dy), k = code(dx,dy);
        if (center[mid]) {
          if (isPower && x+y<mx) verify((k===3&&center[mid]===4)||(k===4&&center[mid]===3),
            "nonextreme singleton has a non-crossing existing competitor");
          continue;
        }
        const old = proposals.get(mid);
        verify(!old || code(old[2],old[3])===k, "simultaneous diagonal crossing");
        if(!old) proposals.set(mid,[x,y,dx,dy]);
        if(!src.has(p))src.set(p,new Set());
        const q = encode(x+dx,y+dy);
        src.get(p).add(q);
        if (x+y<mx) {
          if(!lower.has(p))lower.set(p,{x,y,depth:mx-x-y,targets:new Set()});
          lower.get(p).targets.add(q);
        }
      }
    }
    for(let d=8;d<=limit;d*=2) {
      const k=d-t,h=d/2;
      if (k<0||k>7) continue;
      if(k===5) {
        const m=h-3;
        verify(lower.size===h/2-2,"wrong number of depth-two sources at "+t);
        if(lower.size===0)++emptyPairs;
        for(const {x,y,depth,targets} of lower.values()) {
          const j=x-m;
          verify(depth===2 && (j%4===2 || j%4===3) && targets.size===2,"bad depth-two geometry at "+t);
          const eps=j%4===2 ? 1 : -1;
          const twin=lower.get(encode(x+eps,y-eps));
          verify(twin && twin.targets.size===2 && [...targets].every(q=>twin.targets.has(q)),
            "one-sided depth-two pair at "+t);
        }
      } else verify(lower.size===0,"off-top free source outside paired step at "+t);
      report.push([d,t,proposals.size,lower.size,full?singletonCount:null]);
    }
    if(isPower&&t>=2) verify(proposals.size===4,"wrong even-dyadic increment");
    if(inspect) inspect(t,proposals,latest,degree,stride);
    if(t===limit)break;
    const next = new Set();
    for(const [x,y,dx,dy] of proposals.values()) next.add(add(x,y,dx,dy));
    latest=[...next];
  }
  return { limit, full, emptyPairs, checks:report.length, dyadic:report.filter(v=>v[0]===v[1]),
    paired:report.filter(v=>v[0]-v[1]===5) };
}

function room(h,report,max=2*h,mask=()=>true){
 const edges=new Map(), near=new Map();const P=p=>p.join(","),M=(p,q)=>[p[0]+q[0],p[1]+q[1]].join(","),code=(p,q)=>(q[0]-p[0])*(q[1]-p[1]);
 const add=(p,q,t)=>{
  const k=M(p,q);if(edges.has(k)){
    if(edges.get(k)[3]!==code(p,q))throw new Error("old crossed roof");
    return false;
  }
  edges.set(k,[p,q,t,code(p,q)]);
  for(const [a,b]of [[p,q],[q,p]]){const k=P(a);if(!near.has(k))near.set(k,[]);near.get(k).push(b);}
  return true;
 };
 const lip=i=>[i,h+Math.floor((i+1)/2)],mir=p=>[p[1],p[0]];
 const sum=(p,q)=>[p[0]+q[0],p[1]+q[1]];
 for(let i=0;i<h;i++){const p=[i,h-1-i];add(p,sum(p,[0,1]),0);add(p,sum(p,[1,0]),0);}
 for(let i=0;i<2*h;i++){const p=lip(i),q=lip(i+1);add(p,q,0);add(mir(p),mir(q),0);}
 let heads=[];
 for(let j=1;j<=max+1;j++){
  const cand=new Map(), offers=[];
  function emit(p,q,tag){
   const k=M(p,q), c=code(p,q);
   if(edges.has(k))return;
   const ex=cand.get(k);
   offers.push([p,q,tag]);
   if(ex&&ex.c!==c){ex.bad=true;return;}
   if(!ex)cand.set(k,{p,q,c,bad:false});
  }
  for(const p of heads){
   const n=near.get(P(p));if(n.length!==1||!mask(p))continue;
   const a=p[0]-n[0][0],b=p[1]-n[0][1];
   const dirs=a===0?[[1,b],[-1,b]]:b===0?[[a,1],[a,-1]]:[[a,0],[0,b]];
   for(const d of dirs)emit(p,sum(p,d),false);
  }
  if(j>=3&&j<=2*h&&j%2===1){
   const p=lip(j-1),q=sum(p,[1,-1]);emit(p,q,true);emit(mir(p),mir(q),true);
  }
  const alive=offers.filter(([p,q])=>{const a=cand.get(M(p,q));return a&&!a.bad;});
  report({j,alive,heads,near});
  const newH=new Map();
  for(const c of cand.values())if(!c.bad){
   if(!near.has(P(c.p)))newH.set(P(c.p),c.p);
   if(!near.has(P(c.q)))newH.set(P(c.q),c.q);
  }
  for(const c of cand.values())if(!c.bad)add(c.p,c.q,j);
  heads=[...newH.values()].filter(p=>near.get(P(p)).length===1);
 }
}


function compare(limit, full, sizes) {
  const inside=(h,p)=>p[0]+p[1]>h && 2*p[0]-p[1]<2*h && 2*p[1]-p[0]<2*h;
  const vertex=p=>p.join(",");
  const edge=(p,q)=>(p[0]<q[0]||(p[0]===q[0]&&p[1]<q[1])) ?
    vertex(p)+"|"+vertex(q) : vertex(q)+"|"+vertex(p);
  const local=(h,p)=>[p[0]-h,p[1]-h];
  const actual=new Map();
  const eq=(a,b)=>a.length===b.length&&a.every((i,j)=>i===b[j]);
  const uniqueSort=xs=>[...new Set(xs)].sort();
  check(limit,full,(t,candidates,latest,degree,stride)=>{
    for(const h of sizes)if(2*h<=t&&t<=4*h) {
      const births=[],live=[];
      for(const [x,y,dx,dy] of candidates.values()){
        const p=local(h,[x,y]),q=local(h,[x+dx,y+dy]);
        if(inside(h,p)||inside(h,q))births.push(edge(p,q));
      }
      for(const u of latest){
        if(degree[u]!==1)continue;
        const p=local(h,[Math.floor(u/stride),u%stride]);
        if(inside(h,p))live.push(vertex(p));
      }
      actual.set(h+":"+(t-2*h+1),[uniqueSort(births),uniqueSort(live)]);
    }
  });
  return sizes.map(h=>{
    let cycles=0, edges=0,fresh=0,terminal=-1;
    room(h,({j,alive,heads})=>{
      const resolved=uniqueSort(alive.filter(([p,q])=>inside(h,p)||inside(h,q)).map(([p,q])=>edge(p,q)));
      const hot=uniqueSort(heads.map(p=>{if(!inside(h,p))throw Error("room head outside I on "+h+":"+j);return vertex(p);}));
      const [actualBorn,actualHot]=actual.get(h+":"+j);
      if(!eq(resolved,actualBorn))throw Error("undirected birth difference at "+h+":"+j);
      if(!eq(hot,actualHot))throw Error("fresh singleton difference at "+h+":"+j);
      cycles++;edges+=resolved.length;fresh+=hot.length;
      if(j===2*h+1) {terminal=hot.length;if(terminal!==0)throw Error("room not empty at end");}
    });
    return {h,cycles,edges,fresh,terminal,full};
  });
}
const result = [compare(512,true,[2,4,8,16,32,64,128]),
  compare(2048,false,[4,8,16,32,64,128,256,512])];

console.log(JSON.stringify(result,null,2));
