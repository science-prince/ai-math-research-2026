'use strict';
const fs=require('node:fs'), assert=require('node:assert/strict');
const fixture=JSON.parse(fs.readFileSync(__dirname+'/cut13-cross-fixtures.json','utf8'));
const normalized=(a,b)=>a<b?a+','+b:b+','+a;
function pairs(n){const p=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)p.push([i,j]);return p;}
function verify(z){
  const {a,b,leaveB:L,A_internal_with_apex_B:X,B_leave_with_apex_A:Y}=z;
  const oldA=new Set(pairs(a).map(e=>normalized(...e))),oldB=new Set(L.map(e=>normalized(...e)));
  const cross=new Set();
  const use=(i,j)=>{assert(i>=0&&i<a&&j>=0&&j<b);const k=i*b+j;assert(!cross.has(k));cross.add(k);};
  X.forEach(([i,j,k])=>{assert(oldA.delete(normalized(i,j)));use(i,k);use(j,k);});
  Y.forEach(([i,j,k])=>{assert(oldB.delete(normalized(i,j)));use(k,i);use(k,j);});
  assert.equal(oldA.size,0);assert.equal(oldB.size,0);
  if(a===6)assert.equal(cross.size,a*b);
  return [X.length+Y.length,cross.size];
}
function classify8(deg,A){
  const high=[];for(let i=0;i<8;i++)if(deg[i]>1)high.push(i);
  if(high.length===1){assert.equal(deg[high[0]],7);return 0;}
  if(high.length===2){assert.deepEqual(high.map(i=>deg[i]).sort(),[3,5]);assert(A[high[0]][high[1]]);return 1;}
  assert.deepEqual(high.map(i=>deg[i]),[3,3,3]);
  let n=0;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)n+=A[high[i]][high[j]];
  assert(n===2||n===3);return n;
}
function classify7(deg,A){
  const p=deg.slice().sort((a,b)=>a-b);
  if(p[6]===4){assert.deepEqual(p,[0,0,2,2,2,2,4]);return 2;}
  assert.deepEqual(p,[0,2,2,2,2,2,2]);
  const seen=new Set(), types=[];
  for(let i=0;i<7;i++)if(deg[i]&&!seen.has(i)){
    const q=[i];seen.add(i);
    for(let k=0;k<q.length;k++)for(let j=0;j<7;j++)if(A[q[k]][j]&&!seen.has(j)){q.push(j);seen.add(j);}
    types.push(q.length);
  }
  if(types.length===1){assert.deepEqual(types,[6]);return 0;}
  assert.deepEqual(types,[3,3]);return 1;
}
function enumerate(n,need,odd,classifier){
  const p=pairs(n), A=Array.from({length:n},()=>new Uint8Array(n)),degs=Array(n).fill(0), counts=new Uint32Array(n);
  let tested=0;
  const step=(start,left,mask)=>{
    if(!left){tested++;if(mask===odd)counts[classifier(degs,A)]++;return;}
    for(let k=start;k<=p.length-left;k++){
      const [u,v]=p[k]; A[u][v]=A[v][u]=1;degs[u]++;degs[v]++;
      step(k+1,left-1,mask^(1<<u)^(1<<v));
      A[u][v]=A[v][u]=0;degs[u]--;degs[v]--;
    }
  };
  step(0,need,0);
  return [tested,[...counts].filter(v=>v)];
}
const stats=Object.entries(fixture).map(([n,z])=>[n,...verify(z)]);
assert.equal(stats.length,6);
assert.deepEqual(stats.map(x=>x.slice(1)),[[17,34],[17,34],[17,34],[21,42],[21,42],[21,42]]);
console.log('Literal cross-arc checks:',JSON.stringify(stats));
const e8=enumerate(8,7,255,classify8),e7=enumerate(7,6,0,classify7);
assert.deepEqual(e8,[1184040,[8,840,5040,3360]]);
assert.deepEqual(e7,[54264,[420,70,315]]);
console.log('8-vertex parity census:',JSON.stringify(e8));
console.log('7-vertex parity census:',JSON.stringify(e7));

// Irrespective of the orientation of a packed transitive triple, the star
// centre makes a transitive replacement with one of its three old edges.
let replacements=0;
for(let t=0;t<8;t++){
  const E=pairs(3).map(([i,j],k)=>(t>>k&1)?[i,j]:[j,i]);
  const d=[0,0,0];E.forEach(([i,j])=>d[i]++);
  if(d.every(x=>x===1))continue;
  for(let mark=0;mark<8;mark++){
    assert(E.some(([i,j])=>!((mark>>i&1)&&!(mark>>j&1))));
    replacements++;
  }
}
assert.equal(replacements,48);
console.log('Oriented star-replacement controls:',replacements);
