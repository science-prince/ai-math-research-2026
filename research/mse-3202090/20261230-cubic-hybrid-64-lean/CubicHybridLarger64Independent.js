"use strict";
const assert=require("node:assert/strict");
const prefix=[[1,[7]],[2,[5,13]],[2,[]],[5,[11,31,41,61]]];
const tail=[[7,[71,211,281]],[3,[19,37,73,127,181]],[2,[113]],[11,[23,67,89,331]]];
const W=64,A=1;
const all=prefix.concat(tail);
function maskImage(l){
  const m=new Uint8Array(l);
  for(let j=0;j<l;j++)m[(j*(j-1)*(j+1))%l]=1;
  return m;
}
const images=new Map(all.flatMap(([_,ls])=>ls).map(l=>[l,maskImage(l)]));
function bfsPass(q,e,l){
  const r=q%l;
  if(!r)return true;
  let val=1,b=r;
  for(let x=e;x>0;x=Math.floor(x/2),b=b*b%l)if(x%2)val=val*b%l;
  return images.get(l)[(val+l-r)%l]===1;
}
function bruteFactor(q){for(let d=2;d*d<=q;d++)if(q%d===0)return d;return 0;}
function bfs(q,counts){
  let M=6,es=[2,4];
  for(const [t,[f,ls]] of all.entries()){
    const ne=[];
    for(const e of es)for(let k=0;k<f;k++){
      const c=e+k*M;
      if(ls.every(l=>bfsPass(q,c,l)))ne.push(c);
    }
    es=ne;M*=f;
    counts[t][0]+=es.length;
    if(es.length)counts[t][1]++;
  }
  return es;
}
// Different residue implementation for independent DFS: positive modular
// exponent period and precomputed complete residue sets from the same cube.
const dsets=new Map(all.flatMap(([_,ls])=>ls).map(l=>{
  const st=new Set();
  for(let x=0;x<l;x++)st.add(((x*x%l)*x-x+l)%l);
  return [l,st];
}));
function dfsPass(q,e,l){
  const a=q%l;
  if(!a)return true;
  let v=1;
  for(let i=0;i<e%(l-1);i++)v=v*a%l;
  return dsets.get(l).has((v+l-a)%l);
}
function dfs(q,M,e,k){
  if(k===all.length)return true;
  const [f,ls]=all[k];
  for(let j=0;j<f;j++){
    const r=e+j*M;
    if(ls.every(l=>dfsPass(q,r,l)) && dfs(q,f*M,r,k+1))return true;
  }
  return false;
}
let seed=0n;
const factors=[];
const eligible=[];
for(let j=0;j<W;j++){
  const q=1+24*(A+j),d=bruteFactor(q);
  factors.push(d);
  if(!d){seed|=1n<<BigInt(j);eligible.push(q);}
  else assert(1<d&&d<q&&q%d===0);
}
function asHex(n){return "0x"+n.toString(16);}
if(process.argv.includes("--dump-lean")){
  console.log("def seed64Mask : Nat := "+asHex(seed));
  console.log("def seed64Factors : Array Nat := #["+factors.join(",")+"]\n");
  for(const [k,[f,ls]] of tail.entries()){
    const m=ls.map(l=>{let b=0n;for(let j=0;j<l;j++)if(images.get(l)[j])b|=1n<<BigInt(j);return "("+l+","+asHex(b)+")";});
    console.log("def smallTail"+k+" : MaskStage := ⟨"+f+",["+m.join(",")+"]⟩");
  }
  process.exit();
}
const co=all.map(()=>[0,0]);
for(const q of eligible){
  const es=bfs(q,co);
  assert.deepEqual(es,[]);
  assert.equal(dfs(q,6,2,0)||dfs(q,6,4,0),false);
}
assert.equal(eligible.length,23);
assert.equal(co[3][0],41);
const finalPeriod=all.reduce((x,s)=>x*s[0],6);
assert.equal(finalPeriod,55440);
console.log(JSON.stringify({slots:W,first:1+24*A,last:1+24*(A+W-1),next:1+24*(A+W),
  primeLike:eligible.length,properFactorWitnesses:W-eligible.length,byStageClassPairsAndBases:co,finalPeriod,
  bfsOpen:0,dfsOpen:0}));
