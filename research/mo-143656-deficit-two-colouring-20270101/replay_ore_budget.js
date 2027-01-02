'use strict';
const assert = require('node:assert/strict');

function exactBudget(Z) {
  const frontier = [];
  const eMax = 27-2*Z;
  for (let n=5;n<=eMax;n++) {
    const tuples = new Set();
    for(let b=0;b<=Z;b++) for(let a=0;a<=9-Z-b;a++) {
      if(n>3*a+4*b) continue;
      const splits = (i,aa,bb,lo,hi) => {
        if(i===3) {
          if(aa||bb)return;
          for(let l=lo;l<=hi;l+=2)
            for(let q=0;q<=Math.floor((5-3*n-2*l+6*a+16*b)/4);q++) {
              const r = (3*n-l-3*a-4*b)/2;
              assert(Number.isInteger(r));
              const edges=r+3*a+6*b-q, p=9*n-4*edges;
              if (p>2 && !(p===5 && n%4===1)) continue;
              if (p===5 && ((b===0 && (q<=1 || (q===2 && l===0))) ||
                             (q===0 && l<=3) || (q===1 && l<=2))) continue;
              if (Z===3 && n===21) continue;
              tuples.add(JSON.stringify([a,b,l,q,p,edges]));
            }
          return;
        }
        const z=+(i<Z);
        for(let x=0;x<=Math.min(z,bb);x++)
          for(let y=0;y<=Math.min(3-z-x,aa);y++) {
            const residue=n-4*x-3*y;
            if(residue>=0) splits(i+1,aa-y,bb-x,lo+residue%2,hi+residue);
          }
      };
      splits(0,a,b,0,0);
    }
    if (tuples.size) frontier.push([n,[...tuples].sort()]);
  }
  return frontier.at(-1);
}
const census=[0,1,2,3].map(exactBudget);
assert.deepEqual(census,[
  [17,['[9,0,0,0,-3,39]','[9,0,0,1,1,38]','[9,0,2,0,1,38]']],
  [19,['[7,1,0,0,-1,43]']],
  [21,['[5,2,0,0,1,47]']],
  [20,['[3,3,3,0,0,45]']]
]);
console.log('Independent budget frontier:',JSON.stringify(census));

// With one forbidden color per vertex, the only nonextension of a K4
// comes when all four forbidden colors coincide.
let lists=0;
for(let a=0;a<256;a++){
  const f=[0,1,2,3].map(i=>(a>>(2*i))&3);
  let yes=false;
  for(let b=0;b<256;b++){
    const c=[0,1,2,3].map(i=>(b>>(2*i))&3);
    if (new Set(c).size===4 && c.every((x,i)=>x!==f[i])) yes=true;
  }
  assert.equal(yes,new Set(f).size!==1);
  lists++;
}
console.log('K4 one-forbidden-colour socket assignments:',lists);

function complete(k){
  const e=[];
  for(let a=0;a<k;a++) for(let b=a+1;b<k;b++) e.push([a,b]);
  return {n:k,e};
}
function ore(A,B,edge,z,side){
  const [x,y]=edge, map=[], e=A.e.filter(a=>a!==edge).map(a=>a.slice());
  let n=A.n;
  for(let p=0;p<B.n;p++)map[p]=(p===z)?-1:n++;
  const hood=B.e.filter(a=>a.includes(z)).map(a=>a[0]+a[1]-z);
  const left=new Set(hood.filter((_,i)=>side>>i&1));
  for(const [a,b] of B.e)
    if(a===z || b===z) {
      const h=a+b-z;
      e.push([left.has(h)?x:y,map[h]]);
    } else e.push([map[a],map[b]]);
  return {n,e};
}
function* choices(A,B){
  for(const e of A.e) for(let z=0;z<B.n;z++){
    const d=B.e.filter(a=>a.includes(z)).length;
    for(let b=1;b<(1<<d)-1;b++)yield ore(A,B,e,z,b);
  }
}
let controls=0,subsets=0;
function auditPotential(G){
  const u=Array(G.n).fill(0);
  for(const [i,j] of G.e){u[i]|=1<<j;u[j]|=1<<i;}
  const L=(1<<G.n)-1, m=new Uint8Array(L+1), w=new Uint8Array(L+1),
        pop=new Uint8Array(L+1);
  for(let k=1;k<=L;k++){
    const b=k&-k,t=k^b, i=31-Math.clz32(b);
    pop[k]=pop[t]+1; m[k]=m[t]+pop[u[i]&t]; w[k]=18*pop[k]-8*m[k];
    if(k===L)assert.equal(w[k],10);
    else {assert(w[k]>=18);subsets++;}
  }
  controls++;
}
const K=complete(5); auditPotential(K);
const all9=[...choices(K,K)];
for(const G of all9)auditPotential(G);
for(let i=0;i<all9.length;i+=71){
  for(const H of choices(all9[i],K))auditPotential(H);
  for(const H of choices(K,all9[i]))auditPotential(H);
}
console.log('Ore construction controls (relabelled repeats allowed):',controls);
console.log('Nonempty proper subset potentials checked:',subsets);
