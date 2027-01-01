// Independent audit: assign each surviving edge by its modular sum, then
// verify each color class is exactly one simple (possibly empty) path.
'use strict';
const assert=require('node:assert/strict');
const K=(a,b)=>a<b?[a,b]:[b,a];
function check(n, input) {
  const key=(u,v)=>Math.min(u,v)*n+Math.max(u,v);
  const F=new Set(input.map(([a,b])=>key(a,b)));
  const adj=Array.from({length:n},()=>[]);
  for(const [a,b] of input){adj[a].push(b);adj[b].push(a);}
  const leaf=adj.map(xs=>xs.length<=1);
  const even=adj.some(xs=>(xs.length&1)===0);
  const bdeg=adj.map(xs=>xs.filter(x=>!leaf[x]).length);
  if(!even && adj.some((xs,v)=>2*bdeg[v]>xs.length+1)) return [-1,0];

  const depth=Array(n).fill(0), processed=Array(n).fill(false);
  const marked=new Map(), singleton=new Set();
  const L=Array.from({length:n},()=>[]);
  for(let s=0;s<n;s++) if(!processed[s]){
    const component=[s], local=new Set(component);
    for(const v of component) for(const w of adj[v]) if(!local.has(w)) {
      local.add(w);component.push(w);
    }
    assert.equal(component.reduce((a,v)=>a+adj[v].length,0),2*(component.length-1));
    const root=even?(component.find(v=>!(adj[v].length&1))??s):
      (component.find(v=>!leaf[v] && 2*bdeg[v]<=adj[v].length-1)??s);
    const walk=[[root,-1,0]];
    while(walk.length){
      const [v,p,d]=walk.pop();processed[v]=true;depth[v]=d;
      const next=adj[v].filter(w=>w!==p);
      for(const w of next)walk.push([w,v,d+1]);
      if(!even)next.sort((a,b)=>Number(leaf[a])-Number(leaf[b]));
      if(next.length&1){
        const z=next.pop();singleton.add(key(v,z));L[v].push(z);L[z].push(v);
      }
      while(next.length){
        const a=next.shift(), b=even?next.shift():next.pop();
        const k=key(a,b);
        assert(!F.has(k)&&!marked.has(k));
        marked.set(k,v);L[a].push(b);L[b].push(a);
      }
    }
  }
  assert.equal(F.size,singleton.size+2*marked.size);
  const left=new Set(Array.from({length:n},(_,i)=>i));
  const data=[];
  for(let start=0;start<n;start++)if(left.has(start)&&L[start].length<=1){
    const tr=[];let v=start,wprev=-1;
    while(v!==undefined){assert(left.delete(v));tr.push(v);
      const w=L[v].find(t=>t!==wprev);wprev=v;v=w;
    }
    let center=null,right=0;
    for(let i=1;i<tr.length;i++){
      const m=marked.get(key(tr[i-1],tr[i]));
      if(m!==undefined){assert(center===null);center=m;right=i;}
    }
    data.push({tr,center,right,d:Math.min(...tr.map(x=>depth[x])),idx:data.length});
  }
  assert.equal(left.size,0);
  const full=[];
  if(even){
    const odd=data.filter(h=>h.tr.length&1);
    assert(odd.length>=2 && odd.length%2===0);
    const odds=new Map(odd.map((h,i)=>[h.idx,i&1]));
    const side=[[],[]], temp=Array(n).fill(null);
    // Fixed vertex parities on the odd strings are independent of reversal.
    for(const h of odd)h.tr.forEach((x,j)=>{temp[x]=(j+odds.get(h.idx))&1;});
    for(const h of data.filter(g=>!(g.tr.length&1)).sort((x,y)=>x.d-y.d)){
      const required=h.center===null?0:temp[h.center];
      assert(required!==null);
      const p=(required-h.right)&1;
      side[p].push(h);
      h.tr.forEach((x,j)=>{temp[x]=(j+p)&1;});
    }
    for(const h of odd) if(h.center!==null && ((odds.get(h.idx)+h.right)&1)!==temp[h.center]){
      h.tr.reverse();
    }
    for(const h of [...side[0],odd[0],...side[1],...odd.slice(1)])full.push(...h.tr);
  }else{
    for(const h of data){
      assert.equal(h.tr.length,2);
      if(!leaf[h.tr[0]])h.tr.reverse();
      assert(leaf[h.tr[0]]);
      full.push(...h.tr);
    }
  }
  const pos=Array(n);
  full.forEach((x,j)=>pos[x]=j);
  const owner=(i,j)=>Math.floor(((i+j+1)%n)/2);
  const color=Array.from({length:n/2},()=>new Map());
  const add=(r,u,v)=>{
    const d=color[r];
    if(!d.has(u))d.set(u,[]);
    if(!d.has(v))d.set(v,[]);
    d.get(u).push(v);d.get(v).push(u);
  };
  let outside=false;
  for(const xs of adj)outside||=xs.length>=3;
  for(const e of singleton){
    const a=Math.floor(e/n), b=e%n, jump=Math.abs(pos[a]-pos[b]);
    assert(jump===1||jump===n-1);
  }
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const k=key(full[i],full[j]);
    if(F.has(k))continue;
    const v=marked.get(k);
    if(v!==undefined){
      assert(j-i===1||j-i===n-1);
      const later=j-i===1?j:i;
      assert.equal((pos[v]^later)&1,0);
      const ra=owner(i,pos[v]), rb=owner(j,pos[v]);
      assert.equal(ra,rb);assert.notEqual(ra,owner(i,j));
      assert(F.has(key(full[i],v))&&F.has(key(full[j],v)));
      add(ra,i,j);
    }else add(owner(i,j),i,j);
  }
  for(const d of color){
    if(!d.size)continue;
    let term=0, first=null;
    for(const [u,nb] of d){
      assert(nb.length===1||nb.length===2);
      if(nb.length===1){term++;first=u;}
    }
    assert.equal(term,2);
    const visibility=[first], seen=new Set(visibility);
    for(const x of visibility)for(const y of d.get(x))if(!seen.has(y)){seen.add(y);visibility.push(y);}
    assert.equal(seen.size,d.size);
  }
  return [even?0:1, outside?1:0];
}
function decode(n,id){
  const P=Array(n-2), d=Array(n).fill(1);
  for(let i=0;i<P.length;i++){P[i]=id%n;id=Math.floor(id/n);d[P[i]]++;}
  const F=[];
  for(const x of P){const y=d.findIndex(k=>k===1);F.push(K(x,y));d[x]--;d[y]--;}
  F.push(d.map((k,i)=>k===1?i:-1).filter(i=>i>=0));
  return F;
}
{
  let total=0, even=0, odd=0, reject=0, beyond=0, covered8=0;
  for(let i=0;i<8**6;i++){
    const F=decode(8,i), [k,o]=check(8,F);
    assert(k>=0);total++;covered8++;beyond+=o;
    if(k===0)even++;else odd++;
  }
  let st=21835437;
  const next=(m)=>{st=(Math.imul(st,1664525)+1013904223)>>>0;return (st>>>9)%m;};
  for(const n of [10,12,18,24,40,75+1,100,150]){
    for(let t=0;t<91;t++){
      const F=[];
      for(let i=1;i<n;i++)if(next(17)) F.push([next(i),i]);
      const [k,o]=check(n,F);
      if(k<0){reject++;continue;}
      total++;beyond+=o;if(k===0)even++;else odd++;
    }
  }
  const bad=[[0,1],[0,2],[0,3],[1,4],[1,5],[2,6],[2,7],[3,8],[3,9]];
  assert.equal(check(10,bad)[0],-1);
  assert.equal(check(12,bad)[0],0);
  console.log({total,covered8,even,odd,reject,beyond,
               allOddCoreObstructionAt10:true,sameTreeWithTwoIsolatesAt12:true});
}

