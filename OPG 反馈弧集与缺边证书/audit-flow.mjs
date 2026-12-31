// Node >=18. Exact audit of compressed vs explicitly expanded witness flows.
"use strict";
const ck=(x,s)=>{if(!x)throw Error(s);};
const range=n=>Array.from({length:n},(_,i)=>i);
function curves(le,ri,links){
 const b=le.reduce((a,e)=>a+e,0),k=links.reduce((a,e)=>a+e.cap,0),L=le.length,T=ri.length;
 const n=2+L+T,s=0,t=1,G=Array.from({length:n},()=>[]);
 function add(u,v,c,q){let x={v,c,q,j:G[v].length};G[u].push(x);G[v].push({v:u,c:0,q:-q,j:G[u].length-1});return x;}
 const mandatory=le.map((m,i)=>add(s,2+i,2*m,0));
 const ld=le.map(()=>0),rd=ri.map(()=>0);
 for(const {i,j,cap} of links){add(2+i,2+L+j,cap,0);ld[i]+=cap;rd[j]+=cap;}
 for(let j=0;j<T;j++){
   ck(rd[j]%ri[j]===0,"regular right slot count");
   for(let h=0;h<rd[j]/ri[j];h++)add(2+L+j,t,ri[j],2*h);
 }
 let flow=0,cost=0;const c=[],seg=[];
 function phase(stop){
  while(flow<stop){
   const d=new Float64Array(n).fill(Infinity),p=new Int32Array(n).fill(-1),ed=new Int32Array(n).fill(-1);
   d[s]=0;
   for(let h=1;h<n;h++){
     let ch=false;
     for(let u=0;u<n;u++)if(Number.isFinite(d[u]))for(let j=0;j<G[u].length;j++){
       const e=G[u][j],v=d[u]+e.q;
       if(e.c&&v<d[e.v]){d[e.v]=v;p[e.v]=u;ed[e.v]=j;ch=true;}
     }
     if(!ch)break;
   }
   ck(Number.isFinite(d[t]),"required flow feasible");
   let a=stop-flow;
   for(let u=t;u!==s;u=p[u]){ck(p[u]>=0,"shortest residual path");a=Math.min(a,G[p[u]][ed[u]].c);}
   for(let u=t;u!==s;u=p[u]){const e=G[p[u]][ed[u]];e.c-=a;G[u][e.j].c+=a;}
   if(flow>=2*b){for(let j=1;j<=a;j++)c.push(cost+j*d[t]);seg.push(a);}
   cost+=a*d[t];flow+=a;
  }
 }
 phase(2*b);
 c.push(cost);
 for(let i=0;i<L;i++){
   ck(mandatory[i].c===0,"mandatory two per backward arc");
   G[2+i][mandatory[i].j].c=0; // lower bound is now locked, only new extra flow can reverse
   add(s,2+i,ld[i]-2*le[i],0);
 }
 phase(k);
 return {b,k,c,seg};
}
function block(w,A,O){
 const B=[],P=[],I=[],D=O.length;
 for(let i=0;i<D;i++)for(let j=i+1;j<D;j++){
   const x=O[i],y=O[j];
   if(A(y,x))B.push({x,y,i,j,c:w[x]*w[y]});
   else if(!A(x,y))P.push({x,y,i,j,c:w[x]*w[y]});
 }
 for(let i=0;i<B.length;i++)for(let j=0;j<P.length;j++){
    const q=B[i],p=P[j];let shared=null;
    if(q.x===p.x&&p.j<q.j&&A(p.y,q.y))shared=q.x;
    if(q.y===p.y&&q.i<p.i&&A(q.x,p.x))shared=q.y;
    if(shared!==null)I.push({i,j,cap:q.c*p.c/w[shared]});
 }
 return curves(B.map(b=>b.c),P.map(p=>p.c),I);
}
function micro(w,A,O){
 // Build every oriented arc independently with actual vertex ranks.
 const V=O.flatMap(k=>range(w[k]).map(r=>({k,r})));
 const adj=(i,j)=>V[i].k===V[j].k?V[i].r<V[j].r:A(V[i].k,V[j].k);
 const B=[],P=[],I=[];
 for(let x=0;x<V.length;x++)for(let y=x+1;y<V.length;y++){
  if(adj(y,x))B.push([x,y]);else if(!adj(x,y))P.push([x,y]);
 }
 for(let i=0;i<B.length;i++)for(let j=0;j<P.length;j++){
  const [u,v]=B[i],[x,y]=P[j];
  if(x===u&&y<v&&adj(y,v)||y===v&&u<x&&adj(u,x))I.push({i,j,cap:1});
 }
 return {I,B,P,vars:curves(B.map(()=>1),P.map(()=>1),I)};
}
const R=[4,8,34,65,3,26,21], A=(i,j)=>Boolean(R[i]>>j&1), l=(i,j)=>i-j===1||j-i>=3;
const fa=[2,12,32,16,64,65,2],f=(i,j)=>Boolean(fa[i]>>j&1);
const cases=[
 ["F singleton",range(7).map(()=>1),f,range(7)],
 ["F 2-uniform substitution",range(7).map(()=>2),f,range(7)],
 ["F 3-uniform substitution",range(7).map(()=>3),f,range(7)],
 ["equal five-clique", [1,1,1,1,1,1,1],A,[6,2,5,4,1,3,0]],
 ["five-clique 24", [3,3,5,5,2,3,3],A,[6,2,5,4,1,3,0]],
 ["unequal five-clique", [1,3,4,4,3,2,2],A,[6,2,5,4,1,3,0]],
 ["unequal split sizes", [2,1,5,5,2,3,1],A,[6,2,5,4,1,3,0]],
 ["28-optimum one", [2,4,5,6,5,4,2],l,[0,3,2,1,6,5,4]],
 ["28-optimum two", [2,4,5,6,5,4,2],l,[2,1,0,5,4,3,6]],
 ["zero backward arcs", [1,1,1],(i,j)=>i<j,[0,1,2]],
];
const logs=[];
for(const [tag,w,A,O] of cases){
 const m=micro(w,A,O),q=m.vars,p=block(w,A,O);
 ck(p.b===q.b&&p.k===q.k&&String(p.c)===String(q.c),"entire exact S cost curve agrees");
 const feasible=p.c.findIndex((z,j)=>(2*p.b+j)*j>=2*p.b*z);
 logs.push({tag,actualVertices:w.reduce((a,b)=>a+b,0),beta:p.b,K:p.k,Svalues:p.c.length,
    minAt2B:p.c[0],maxCost:p.c.at(-1),flowSegments:p.seg.length,certS:feasible<0?null:2*p.b+feasible});
}
const F=micro(range(7).map(()=>1),f,range(7)), [w1,w2]=range(2).map(i=>F.I.filter(z=>z.i===i).map(z=>F.P[z.j]));
const deg=F.P.map((_,j)=>F.I.filter(z=>z.j===j).length);
ck(String(F.B)==="0,5,1,6"&&String(w1)==="0,2,1,5"&&String(w2)==="1,4,1,5,2,6,3,6","F exact official witnesses");
ck(F.I.filter(z=>z.i===0).reduce((a,x)=>a+2/deg[x.j],0)===3,"F inverse load exactly 3/2");
const ce=curves([1,1,1],range(7).map(()=>1),
 [[0,0],[0,1],[1,0],[1,1],[2,2],[2,3],[2,4],[2,5],[2,6]].map(([i,j])=>({i,j,cap:1})));
ck(String(ce.c)==="4,4,4,4"&&2*ce.b*ce.c.at(-1)<=(ce.k-2*ce.b)*ce.k,"abstract Hall fail but variance holds");
// Verify the two edge-disjoint directed cycles and no directed triangles of F independently.
const cyclic=[[0,1,2,5],[1,3,4,6]].flatMap(C=>C.map((u,i)=>[u,C[(i+1)%4]]));
ck(cyclic.every(([i,j])=>f(i,j))&&new Set(cyclic.map(x=>String(x))).size===8,"two directed edge-disjoint cycles");
for(let i=0;i<7;i++)for(let j=0;j<7;j++)for(let k=0;k<7;k++)ck(!(f(i,j)&&f(j,k)&&f(k,i)),"F 3-free");
const total=logs.reduce((a,l)=>a+l.Svalues,0);
console.log("flow curves",JSON.stringify(logs));
console.log("totals",JSON.stringify({instances:logs.length,valuesCompared:total,Fbackward:F.B,Fwitnesses:[w1,w2],FloadFirst:"3/2",varianceAbstract:ce.c}));
