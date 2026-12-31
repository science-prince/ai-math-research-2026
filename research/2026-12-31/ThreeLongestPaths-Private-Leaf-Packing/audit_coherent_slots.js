// Independent audit of fixed paths and rows; no use of construction functions.
"use strict";
const input=[[[8,0,9,1,10,2,11,3,12,4,13,14,15,16,17,18,5,19,6,20,7,21],[22,0,23,1,24,2,25,3,26,27,28,29,30,31,4,32,5,33,6,34,7,35],[36,13,37,14,38,15,39,16,40,17,41,18,42,26,43,27,44,28,45,29,46,30,47,31,48]],[[8,0,9,1,10,2,11,3,12,4,13,14,15,16,17,5,18,6,19,7,20],[21,0,22,2,23,1,24,3,25,4,26,27,28,29,30,31,5,32,6,33,7,34],[35,13,36,14,37,15,38,16,39,17,40,10,41,26,42,27,43,28,44,29,45,30,46,31,47]]];
const rows=[[[8,0,9,1,10,2,11,3,26,43,27,44,28,45,29,46,30,47,31,48],[21,7,20,6,19,5,32,4,12,3,26,42,18,41,17,40,16,39,15,38,14,37,13,36],[22,0,23,1,24,2,25,3,26,27,28,29,30,31,4,13,14,15,16,17,18,5,33,6,34,7,35]],[[8,0,22,2,23,1,24,3,12,4,13,14,15,16,17,40,10,41,26,27,28,29,30,31,5,18,6,19,7,20],[8,0,22,2,23,1,24,3,12,4,26,41,10,40,17,5,18,6,19,7,20],[21,0,9,1,10,2,11,3,25,4,13,14,15,16,17,5,32,6,33,7,34],[21,0,9,1,10,2,11,3,25,4,26,27,28,29,30,31,5,32,6,33,7,34],[35,13,36,14,37,15,38,16,39,17,40,10,41,26,42,27,43,28,44,29,45,30,46,31,47],[35,13,36,14,37,15,38,16,39,17,40,10,41,26,42,27,43,28,44,29,45,30,46,31,47]]];
const specs=[{k:1,n:49,m:66,s:{"3,26":2}},{k:2,n:48,m:65,s:{"10,40":2,"10,41":2,"17,40":2,"26,41":2}}];
const key=(u,v)=>u<v?u+","+v:v+","+u;
function count(paths){
  const dict=new Map();
  for(const row of paths)for(let j=1;j<row.length;j++){
    const k=key(row[j-1],row[j]);dict.set(k,(dict.get(k)||0)+1);
  }
  return dict;
}
function check(ok,detail){if(!ok)throw new Error(detail);}
for(let i=0;i<2;i++){
  const P=input[i],Q=rows[i], spec=specs[i], V=new Set(P.flat()), start=count(P), end=count(Q);
  const leaves=new Set(P.flatMap(p=>[p[0],p[p.length-1]]));
  const degree=new Map([...V].map(v=>[v,0]));
  for(const k of start.keys()) for(const v of k.split(",").map(Number))degree.set(v,degree.get(v)+1);
  check(V.size===spec.n&&start.size===spec.m&&leaves.size===6&&[...leaves].every(v=>degree.get(v)===1),"size and six leaves");
  const pair=[...Array(3).keys()].map((x)=>P[x].filter(v=>P[(x+1)%3].includes(v)).length).sort();
  check(String(pair)==="6,6,8"&&!P[0].some(v=>P[1].includes(v)&&P[2].includes(v)),"large pair intersections and no triple");
  check([...start.values()].every(t=>t===1)&&Q.length===3*spec.k,"row and baseline counts");
  for(const p of Q){
    check(new Set(p).size===p.length&&p.every(v=>V.has(v)),"simple row on declared vertices");
    for(let j=1;j<p.length;j++)check(start.has(key(p[j-1],p[j])),"edge from declared graph");
  }
  const d={};
  for(const e of start.keys()){
    const surplus=(end.get(e)||0)-start.get(e)*spec.k;
    check(surplus>=0,"domination");
    if(surplus)d[e]=surplus;
  }
  check(JSON.stringify(Object.entries(d).sort())===JSON.stringify(Object.entries(spec.s).sort()),"exact surplus");
  if(i===1){
    const vertex=10, incident=Object.entries(d).filter(([e])=>e.split(",").map(Number).includes(vertex));
    check(degree.get(vertex)===4&&incident.reduce((s,[,v])=>s+v,0)===4,"specified-surplus capacity");
    const half=[17,40,10,41,26], odd=new Set();
    for(let j=1;j<half.length;j++)for(const w of [half[j-1],half[j]])odd.has(w)?odd.delete(w):odd.add(w);
    check(String([...odd].sort((a,b)=>a-b))==="17,26","odd-degree normalized half");
  }
  console.log("case",i+1,"vertices",V.size,"edges",start.size,"rows",Q.length,
    "total edges",P.reduce((s,p)=>s+p.length-1,0),Q.reduce((s,p)=>s+p.length-1,0),
    "surplus",JSON.stringify(Object.entries(d).sort()));
}
