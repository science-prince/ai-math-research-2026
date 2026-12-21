"use strict";
const assert=(x,m="verification mismatch")=>{if(!x)throw Error(m)};
function assign(edges, p, q){
  const N=edges.length, budget=[p,q], used=[0,0];
  const color=[Array(N),Array(N)];
  const ids=edges.map((_,i)=>i);
  function bucket(E,side){
    const D=new Map();
    E.forEach(i=>{const c=edges[i][side]; if(!D.has(c))D.set(c,[]);D.get(c).push(i)});
    return [...D.entries()].filter(x=>x[1].length>=2).sort((a,b)=>b[1].length-a[1].length||a[0]-b[0]);
  }
  function fresh(side){used[side]++;return -used[side]}
  function grouped(E,side,star){
    const [center,S]=star, I=new Set(S), lab=fresh(1-side);
    S.forEach(i=>{color[side][i]=center;color[1-side][i]=lab});
    return E.filter(i=>!I.has(i));
  }
  function split(E,side,star){
    const [center,S]=star, I=new Set(S);
    assert(S.every(i=>E.filter(j=>edges[i][1-side]===edges[j][1-side]).length===1));
    S.forEach((i,k)=>{color[side][i]=k?fresh(side):center;color[1-side][i]=edges[i][1-side]});
    return E.filter(i=>!I.has(i));
  }
  function matching(E){E.forEach(i=>{for(let side=0;side<2;side++)color[side][i]=edges[i][side]})}
  function go(E,p,q){
    assert(E.length<=2*(p+q)+1);
    const L=bucket(E,0),R=bucket(E,1);
    if(!L.length&&!R.length){matching(E);return}
    if(p===q&&p===1){
      const side=(L[0]?.[1].length??0)>=(R[0]?.[1].length??0)?0:1;
      E=grouped(E,side,(side?R:L)[0]);
      assert(E.length<=3);
      const opp=bucket(E,1-side),rem=bucket(E,side);
      if(opp.length){E=grouped(E,1-side,opp[0]);assert(E.length<=1)}
      else if(rem.length){assert(rem.length===1&&rem[0][1].length===2);E=split(E,side,rem[0])}
      matching(E);return;
    }
    if(p===q){
      assert(p>=2);
      if(L.length)go(grouped(E,0,L[0]),p,q-1);
      else go(grouped(E,1,R[0]),p-1,q);
      return;
    }
    assert(Math.abs(p-q)===1&&Math.min(p,q)>=1);
    const big=p>q?0:1, small=1-big, branches=small?R:L, stars=big?R:L;
    if(branches.length){
      const reduced=grouped(E,small,branches[0]);
      go(reduced,Math.min(p,q),Math.min(p,q));return;
    }
    for(let j=0;j<stars.length;j++){
      E=j<Math.min(p,q)?grouped(E,big,stars[j]):split(E,big,stars[j]);
    }
    matching(E);
  }
  go(ids,p,q);
  for(let side=0;side<2;side++){
    assert(used[side]<=budget[side]);
    for(let i=0;i<N;i++)assert(Number.isInteger(color[side][i])&&(color[side][i]<0||color[side][i]===edges[i][side]));
  }
  for(let i=0;i<N;i++)for(let j=0;j<i;j++){
    const eq=color[0][i]===color[0][j];
    assert(eq===(color[1][i]===color[1][j]));
    if(eq)assert(edges[i][0]===edges[j][0]||edges[i][1]===edges[j][1]);
  }
}
function exhaustive(t,p,q){
  let count=0;
  function compositions(rem,m,L=[]){
    if(!rem){
      const label=L.flatMap((s,i)=>Array(s).fill(i)),R=[], seen=[];
      function grow(x,k){
        if(x===t){assign(label.map((v,i)=>[v,R[i]]),p,q);count++;return}
        const flag=1<<label[x];
        for(let j=0;j<=k;j++) if(!((seen[j]||0)&flag)){
          seen[j]=(seen[j]||0)^flag;R[x]=j;grow(x+1,Math.max(k,j+1));seen[j]^=flag;
        }
      }
      grow(0,0);return;
    }
    for(let z=Math.min(m,rem);z>=1;z--)compositions(rem-z,z,L.concat([z]));
  }
  compositions(t,t);
  return count;
}
for(const [t,p,q] of [[5,1,1],[7,2,1],[9,2,2]])console.log("literal incidence fixtures",t,p,q,exhaustive(t,p,q));
let seed=87654321;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
let random=0;
for(let s=3;s<=8;s++)for(let mode=0;mode<3;mode++)for(let i=0;i<300;i++){
  const p=s+(mode===1),q=s+(mode===2), t=2*(p+q)+1,
   l=2+rand(t-1),r=Math.max(Math.ceil(t/l),2)+rand(t-1), opts=[];
  for(let x=0;x<l;x++)for(let y=0;y<r;y++)opts.push([x,y]);
  for(let j=0;j<t;j++){
    let k=j+rand(opts.length-j);[opts[j],opts[k]]=[opts[k],opts[j]];
  }
  assign(opts.slice(0,t),p,q);random++;
}
console.log("large seeded signed-cap fixtures",random);
let sharp=0;
for(let p=1;p<=9;p++){
  const E=2*p+1;
  for(let s=0;s<=E;s++){const l=s,r=E-s;assert(l>p||r>p);sharp++}
  const good=Array.from({length:2*E},(_,j)=>[Math.floor(j/2),j]);
  // The lower-bound example frees one additional slot on the left.
  assign(good,p+1,p);
}
console.log("sharp-star workload allocations",sharp);
let quotient=0, rainbow=0;
for(let a=3;a<=20;a++)for(let b=a+3;b<=60;b++){
  let k=a+b-1,c=a-2,t=b+1,h=k-1;
  for(let u=0;u<c;u++)for(let x=0;x<=c;x++){
    assert(x<=u||c-x<=c-1-u);
    quotient++;
  }
  for(const d of [a-1,b-1,h])for(let u=0;u<=Math.min(d,t);u++)
   if(d-u<c){assert(d+t-u<=h);rainbow++}
}
console.log("quotient allocation/rainbow arithmetic",quotient,rainbow);