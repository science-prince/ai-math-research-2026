function main(){
  const p=41, fm=(1<<20)-1;
  function enumAnchored(k,visit){
    const s=Array(k).fill(0);
    function go(i,lo){if(i===k){visit(s);return;}for(let j=lo;j<=p-k+i;j++){s[i]=j;go(i+1,j+1)}}
    go(1,1);
  }
  function isCanonical(s){
    const k=s.length;
    for(let i=1;i<k;i++)for(let j=1;j<k;j++){
      const y=(i+j<k?s[i+j]:s[i+j-k]+p)-s[i];
      if(y<s[j]) return false;if(y>s[j]) break;
    }
    return true;
  }
  function canonical(s){
    s=s.slice().sort((a,b)=>a-b);
    const k=s.length;let best;
    for(let i=0;i<k;i++){
      let row=Array.from({length:k},(_,j)=>(i+j<k?s[i+j]:s[i+j-k]+p)-s[i]);
      if(!best) best=row;else for(let j=1;j<k;j++){if(row[j]<best[j]){best=row;break}if(row[j]>best[j])break}
    }
    return best;
  }
  function key(s){return s.reduce((a,b)=>a*p+b,0);}
  function diff(s){
    let mask=0;
    for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++){
      const d=s[j]-s[i], x=1<<(Math.min(d,p-d)-1);
      if(mask&x)return null;mask|=x;
    }
    return mask;
  }
  const five=new Map(),masks=new Map();let fiveOrbs=0;
  enumAnchored(5,s=>{if(!isCanonical(s))return;fiveOrbs++;const m=diff(s);if(m===null)return;const k=key(s);five.set(k,s.slice());if(!masks.has(m))masks.set(m,[]);masks.get(m).push(k);});
  const pairs=[];
  for(const [m,ks] of masks)if(m<(fm^m)&&masks.has(fm^m))for(const a of ks)for(const b of masks.get(fm^m))pairs.push([a,b].sort((x,y)=>x-y));
  const sortedPairs=pairs.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  const seen=new Set(),reps=[];
  for(const [a,b] of sortedPairs){
    if(seen.has(a+","+b))continue;let ob=new Set();
    for(let u=1;u<p;u++){
      const keys=[a,b].map(x=>key(canonical(five.get(x).map(y=>u*y%p)))).sort((x,y)=>x-y);
      const k=keys.join(",");seen.add(k);ob.add(k);
    }
    reps.push({pair:[five.get(a),five.get(b)],orbitLength:ob.size});
  }
  function k3(a,b,c){
    const x=b-a,y=c-a;
    return Math.min(x*p+y,(y-x)*p+(p-x),(p-y)*p+(p+x-y));
  }
  const tri=new Map();
  enumAnchored(3,s=>{const k=k3(...s);if(!tri.has(k))tri.set(k,tri.size)});
  function get3(s){
    let ids=[];
    for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++)for(let k=j+1;k<s.length;k++)ids.push(tri.get(k3(s[i],s[j],s[k])));
    return ids;
  }
  const passed=[];
  for(const rep of reps){rep.old=[...new Set(rep.pair.flatMap(get3))].sort((a,b)=>a-b);rep.opts=[]}
  let sixOrbs=0,internally=0;
  enumAnchored(6,s=>{if(!isCanonical(s))return;sixOrbs++;const ids=get3(s);if(new Set(ids).size!==20)return;internally++;for(const rep of reps)if(!rep.old.some(x=>ids.includes(x)))rep.opts.push([s.slice(),ids]);});
  return {fiveOrbs,validFive:five.size,masks:masks.size,pairCount:pairs.length,reps,triSize:tri.size,sixOrbs,internally};
}

function exactcover(input, goalRows){
  const goal=new Uint32Array(Math.ceil(goalRows/32)), block=[];
  for(let j=0;j<goalRows;j++)goal[j>>>5]|=1<<(j&31);
  for(const a of input){
    const m=new Uint32Array(goal.length);
    for(const j of a)m[j>>>5]|=1<<(j&31);
    block.push(m);
  }
  const width=input[0].length, need0=goalRows/width, path=[];
  const stats=Array.from({length:need0+1},()=>[0,0,0,0,0]);
  const roots=[];
  function search(active,used,left){
    const lev=need0-left, st=stats[lev];
    st[0]++;if(left===0){st[4]++;return true;}
    if(active.length<left){st[1]++;return false}
    const counts=new Uint32Array(goalRows);
    for(const k of active)for(const r of input[k])counts[r]++;
    let rbest=-1, cb=active.length+1;
    for(let j=0;j<goalRows;j++)if(((used[j>>>5]>>>(j&31))&1)===0&&counts[j]<cb){
      cb=counts[j];rbest=j;if(cb===0){st[2]++;return false}
    }
    st[3]+=cb;
    const w=rbest>>>5, mask=1<<(rbest&31);
    for(const k of active)if(block[k][w]&mask){
      const b=block[k], next=[];
      outer:for(const l of active){
        const a=block[l];
        for(let t=0;t<goal.length;t++)if(a[t]&b[t])continue outer;
        next.push(l);
      }
      const current=used.map((v,j)=>v|b[j]);
      path.push(k);
      if(search(next,current,left-1))return true;
      path.pop();
      if(!lev)roots.push(k);
    }
    return false;
  }
  const found=search(input.map((_,i)=>i),new Uint32Array(goal.length),need0);
  return {found,path,stats,rootBranches:roots.length};
}

const e=main();
console.log(JSON.stringify({
  orbits5:e.fiveOrbs, valid5:e.validFive, masks5:e.masks, pairs:e.pairCount,
  affineClasses:e.reps.length, orbits3:e.triSize, orbits6:e.sixOrbs, valid6:e.internally
}));
if (e.fiveOrbs!==18278||e.validFive!==4048||e.masks!==2024||e.pairCount!==8||
    e.reps.length!==1||e.triSize!==260||e.sixOrbs!==109668||e.internally!==76648)
  throw Error("unexpected orbit counts");
if(!exactcover([[0,1],[2,3]],4).found||exactcover([[0,1],[1,2],[1,3]],4).found)
  throw Error("search smoke test failed");
for(const x of e.reps){
  const im=new Map();
  for(let i=0;i<e.triSize;i++)if(!x.old.includes(i))im.set(i,im.size);
  const a=x.opts.map(y=>y[1].map(i=>im.get(i)));
  const result=exactcover(a,im.size);
  console.log(JSON.stringify({pair:x.pair,orbitLength:x.orbitLength,
                              precovered:x.old.length,rows:im.size,options:a.length,
                              ...result}));
  if(x.orbitLength!==8||x.old.length!==20||im.size!==240||a.length!==8406||
     result.found||result.rootBranches!==605)
    throw Error("expected exhaustive nonexistence, not reproduced");
}

