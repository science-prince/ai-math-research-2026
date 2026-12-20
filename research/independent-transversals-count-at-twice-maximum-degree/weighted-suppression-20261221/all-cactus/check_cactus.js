'use strict';

const assert=require('node:assert/strict');
let seed=0.0+0x7c581e67;
const rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};
const shuffle=a=>{for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;};
const pow=(v,n)=>BigInt(v)**BigInt(n);
const sum=xs=>xs.reduce((x,y)=>x+y,0n);
const ids=n=>[...Array(n).keys()];
const key=(a,b)=>a<b?a+'/'+b:b+'/'+a;

class Cactus {
  constructor(d,Q){this.d=d;this.Q=Q;this.width=2*d;this.inc=[[]];this.blocks=[];this.edges=new Map();}
  append(root,n) {
    assert(root<this.inc.length&&n>=2);
    const seq=[root];
    for(let i=1;i<n;i++){seq.push(this.inc.length);this.inc.push([]);}
    const block=this.blocks.length;this.blocks.push(seq);
    seq.forEach(v=>this.inc[v].push(block));
    const ecount=n===2?1:n;
    for(let i=0;i<ecount;i++) {
      const a=seq[i],b=seq[(i+1)%n],e=key(a,b);
      assert(!this.edges.has(e));
      this.edges.set(e,{a,b,M:ids(this.width).map(()=>Array(this.width).fill(0))});
    }
    return seq;
  }
  edge(a,b){return this.edges.get(key(a,b));}
  conflict(a,x,b,y) {const e=this.edge(a,b);return !e?0:e.a===a?e.M[x][y]:e.M[y][x];}
  comp(a,x,b,y){return BigInt(this.Q-this.conflict(a,x,b,y));}
  assign(a,x,b,y,t){const e=this.edge(a,b);if(e.a===a)e.M[x][y]=t;else e.M[y][x]=t;}
  deg(){
    const d=ids(this.inc.length).map(()=>Array(this.width).fill(0));
    for(const {a,b,M} of this.edges.values())for(let x=0;x<this.width;x++)for(let y=0;y<this.width;y++){
      const v=M[x][y]; assert(Number.isInteger(v)&&v>=0&&v<=this.Q);
      d[a][x]+=v; d[b][y]+=v;
    }
    for(const p of d)for(const v of p)assert(v<=this.d*this.Q);
    return d;
  }
  fill(pass) {
    const cur=this.deg(),cap=this.d*this.Q, es=[...this.edges.values()];
    function combine(es,w,Q){
      const options=es.flatMap(e=>ids(w).flatMap(x=>ids(w).map(y=>({e,x,y}))));
      for(const {e,x,y} of shuffle(options)){
        const max=Math.min(Q-e.M[x][y],cap-cur[e.a][x],cap-cur[e.b][y]);
        if(max&&rnd(5)!==0){
          const add=rnd(3)===0?max:1+rnd(max);
          e.M[x][y]+=add;cur[e.a][x]+=add;cur[e.b][y]+=add;
        }
      }
    }
    if(pass%3===0)combine(es.filter(()=>rnd(3)===0),this.width,this.Q);
    combine(es,this.width,this.Q);
    if(pass%2===0)combine(es,this.width,this.Q);
    this.deg();
  }
}

function exactMessages(g) {
  const nm=new Map(),bm=new Map(), I=ids(g.width);
  function fromVertex(v,blocked) {
    const name=v+':'+blocked;
    if(nm.has(name))return nm.get(name);
    const subs=g.inc[v].filter(j=>j!==blocked).map(j=>fromBlock(j,v));
    const answer={n:0,e:0,arr:I.map(()=>1n),verts:[]};
    for(const s of subs){
      answer.n+=s.n;answer.e+=s.e;
      answer.verts.push(...s.verts);
      for(const i of I)answer.arr[i]*=s.arr[i];
    }
    nm.set(name,answer);
    return answer;
  }
  function fromBlock(j,v) {
    const name=j+':'+v;
    if(bm.has(name))return bm.get(name);
    const seq0=g.blocks[j],off=seq0.indexOf(v);
    assert(off>=0);
    const seq=seq0.slice(off).concat(seq0.slice(0,off));
    const subs=seq.slice(1).map(u=>fromVertex(u,j));
    const answer={n:seq.length-1,e:seq.length===2?1:seq.length,arr:null,verts:seq.slice(1)};
    for(const s of subs){answer.n+=s.n;answer.e+=s.e;answer.verts.push(...s.verts);}
    answer.arr=I.map(x=>{
      if(seq.length===2)return sum(subs[0].arr.map((m,y)=>m*g.comp(v,x,seq[1],y)));
      let vector=I.map(y=>y===x?1n:0n);
      for(let i=1;i<seq.length;i++){
        const prior=vector;
        vector=I.map(y=>subs[i-1].arr[y]*sum(prior.map((p,z)=>p*g.comp(seq[i-1],z,seq[i],y))));
      }
      return sum(vector.map((m,y)=>m*g.comp(seq.at(-1),y,v,x)));
    });
    bm.set(name,answer);
    return answer;
  }
  return {fromVertex,fromBlock};
}
function brute(g,vertices,fixed=null) {
  assert.equal(new Set(vertices).size,vertices.length);
  const I=ids(g.width), assigned=Array(g.inc.length);
  function go(i,P){
    if(i===vertices.length)return P;
    const v=vertices[i];
    let acc=0n;
    for(const x of fixed&&fixed[0]===v?[fixed[1]]:I){
      let z=P;
      for(let s=0;s<i;s++){
        const u=vertices[s];if(g.edge(u,v))z*=g.comp(u,assigned[u],v,x);
      }
      if(z){assigned[v]=x;acc+=go(i+1,z);}
    }
    return acc;
  }
  return go(0,1n);
}
const stats={templates:0,weighted:0,integral:0,rootedOrientedBranches:0,
             fixedRootChoices:0,tightFixedRootChoices:0,bruteGraphs:0,bruteBranches:0,
             types:{},marksWithMultipleChildBlocks:0};
function test(g,bruteToo) {
  g.deg();
  const {fromVertex,fromBlock}=exactMessages(g);
  const n=g.inc.length, scale=pow(g.d,n)*pow(g.Q,g.edges.size);
  const tot=sum(fromVertex(0,-1).arr);
  assert(tot>=2n*scale);
  if(g.blocks.length>=2)assert(4n*tot>=9n*scale);
  for(let v=0;v<n;v++)if(g.inc[v].length>=2){
    const r=g.inc[v].length,rootTot=sum(fromVertex(v,-1).arr);
    assert.equal(tot,rootTot);
    assert(rootTot*pow(2,r)>=scale*pow(3,r));  // 2c(2c)^(r-1) = (3/2)^r
  }
  stats.templates++; stats[g.Q===1?'integral':'weighted']++;
  if(bruteToo){assert.equal(tot,brute(g,ids(n)));stats.bruteGraphs++;}
  for(let j=0;j<g.blocks.length;j++)for(const v of g.blocks[j]){
    const b=g.blocks[j],i=b.indexOf(v);
    const ns=b.length===2?[b[1-i]]:[b[(i+1)%b.length],b[(i+b.length-1)%b.length]];
    const mark=b.filter(u=>u!==v&&g.inc[u].length>=2);
    stats.marksWithMultipleChildBlocks+=mark.filter(u=>g.inc[u].length>=3).length;
    const type=b.length===2?'bridge':mark.length===0?'cycle_bare':mark.length>=2?'cycle_multiple_marks':
      !ns.includes(mark[0])?'cycle_one_interior':b.length===3?'triangle_one_mark':'long_cycle_one_adjacent';
    const p=fromBlock(j,v), den=pow(g.d,p.n)*pow(g.Q,p.e);
    stats.rootedOrientedBranches++;
    stats.types[type]=(stats.types[type]||0)+1;
    for(let x=0;x<g.width;x++){
      const S=ns.reduce((E,u)=>E+ids(g.width).reduce((A,y)=>A+g.conflict(v,x,u,y),0),0);
      const lim=4n*BigInt(g.d*g.Q)*p.arr[x];
      const min=3n*BigInt(2*g.d*g.Q-S)*den;
      assert(lim>=min,JSON.stringify({j,v,x,type,S,d:g.d,Q:g.Q,L:lim.toString(),R:min.toString()}));
      stats.fixedRootChoices++;
      if(lim===min)stats.tightFixedRootChoices++;
    }
    if(bruteToo && p.n<=5){
      const x=rnd(g.width);
      assert.equal(p.arr[x],brute(g,[v,...p.verts],[v,x]));
      stats.bruteBranches++;
    }
  }
}

// Empty / single-block boundaries and the exact marked triangle 6<8 obstruction.
for(let d=1;d<=4;d++){
  let a=new Cactus(d,1); test(a,true);
  for(let m=2;m<=8;m++){let g=new Cactus(d,1);g.append(0,m);g.fill(d+m);test(g,d<=2&&m<=5);}
}
{
  const g=new Cactus(2,1);
  const [root,u,v]=g.append(0,3);
  const [,p]=g.append(root,2);
  for(let x=0;x<2;x++){g.assign(root,x,u,3,1);g.assign(root,x,v,3,1);}
  for(let z=0;z<3;z++){g.assign(u,z,v,z,1);g.assign(u,z,v,(z+1)%3,1);}
  g.assign(p,0,root,2,1);g.assign(p,0,root,3,1);
  assert.equal(brute(g,[p,root,u,v],[p,0]),6n);
  test(g,true);
}
for(let it=0;it<1100;it++){
  const d=1+rnd(4), Q=[1,1,2,3,4,7][rnd(6)];
  const g=new Cactus(d,Q);
  if(it%4===0){
    const b=g.append(0,3+rnd(6));
    g.append(b[1],2+rnd(4));   // Probes the sole adjacent mark branch case.
  }else if(it%4===1){
    const b=g.append(0,3+rnd(6));
    g.append(b[1],3);g.append(b.at(-1),2);g.append(b[1],2);
  }else if(it%4===2){
    const b=g.append(0,4+rnd(5));g.append(b[2],2); // Sole interior mark from root 0.
  }else{
    const blocks=1+rnd(9);
    for(let j=0;j<blocks;j++)g.append(rnd(g.inc.length),2+rnd(6));
  }
  g.fill(it);
  test(g,d<=2&&g.inc.length<=8);
}
console.log(JSON.stringify(stats,null,2));
