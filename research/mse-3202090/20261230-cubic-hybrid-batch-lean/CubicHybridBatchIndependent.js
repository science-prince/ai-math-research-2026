"use strict";
const assert=require("node:assert/strict");
const first=[[1,[7]],[2,[5,13]],[2,[]],[5,[11,31,41,61]]];
const tail=[[7,[71,211,281]],[3,[19,37,127,181]],[2,[113]],[11,[23,67,89,331]]];
const oldFirst=[[1,[7]],[2,[5,13]],[2,[]],[5,[11,31,41]]];
const moduli=[7,5,13,11,31,41,61];
const all=new Set([...moduli,...tail.flatMap(x=>x[1])]);
const image=(p)=>new Set(Array.from({length:p},(_,i)=>(i*i*i-i)%p));
const images=new Map([...all].map(p=>[p,image(p)]));

function pow(a,e,p){let b=1;for(;e>0;e=Math.floor(e/2),a=a*a%p)if(e%2)b=b*a%p;return b;}
function pass(q,e,l){
  let r=q%l;
  return r===0||images.get(l).has((pow(r,e,l)+l-r)%l);
}
function walk(q,stages){
  let es=[2,4],d=6;
  for(const [f,tests] of stages){
    const x=[];
    for(const e of es)for(let k=0;k<f;k++){
      const r=e+k*d;
      if(tests.every(l=>pass(q,r,l)))x.push(r);
    }
    es=x;d*=f;
  }
  return es;
}
function cacheData(w){
  const masks=new Map();
  let count=0;
  for(let j=0;j<w;j++){
    const es=walk(25+24*j,first);
    count+=es.length;
    for(const e of es)masks.set(e,(masks.get(e)||0n)|(1n<<BigInt(j)));
  }
  return [masks.size,[...masks.values()].reduce((x,y)=>x|y,0n),count];
}
function prepare(l){
  const hex=x=>"0x"+x.toString(16);
  const im=[...images.get(l)].reduce((b,x)=>b|(1n<<BigInt(x)),0n);
  const masks=Array(l-1).fill(0n);
  for(let j=0;j<l;j++){
    let r=(1+24*j)%l,v=1;
    for(let e=0;e<l-1;e++){
      if(!r||images.get(l).has((v+l-r)%l))masks[e]|=1n<<BigInt(j);
      v=v*r%l;
    }
  }
  return "def data"+l+" : CachedLocal := ⟨"+l+","+hex(im)+",#["+masks.map(hex).join(",")+"]⟩";
}
if(process.argv.includes("--dump-lean")){
  for(const l of moduli)console.log(prepare(l)+"\n");
  process.exit();
}
const expected=[
  [42,38,1853179360049n,149],
  [256,40,53707591398366597023233070436339468188968735381882160931199860347218052051761n,951],
  [1024,40,0n,
   3976]
];
expected[2][2]=BigInt("153583159948821206256564165106093682244657782831679731917164476144865455929743204464733852166060475857357179537947176916074068088619807382522547895492504921974749204294369670706853504937601738562716745246171636333213498255757345498370536001724673535352801309211832314642846621628741406121814999971719705850673");
for(const [w,k,b,n] of expected){
  const d=cacheData(w);
  assert.deepEqual(d,[k,b,n]);
  console.log(JSON.stringify({prefixWidth:w,classes:k,union:b.toString(),classSlotPairs:n}));
}
const choose=q=>Array.from({length:35},(_,i)=>i+2).every(d=>q<=d||q%d!==0);
const rows=Array.from({length:42},(_,i)=>25+24*i).filter(choose);
let statePairs=0,oldStatePairs=0,atEnd=0,oldAtEnd=0;
for(const q of rows){
  statePairs+=walk(q,first).length;
  oldStatePairs+=walk(q,oldFirst).length;
  atEnd+=walk(q,first.concat(tail)).length;
  oldAtEnd+=walk(q,oldFirst.concat(tail)).length;
}
assert.equal(atEnd,0);
assert.equal(oldAtEnd,0);
console.log(JSON.stringify({fullSampleSlots:42,qMin:25,qMax:1009,primeLike:rows.length,
  newPrefixStatePairs:statePairs,oldPrefixStatePairs:oldStatePairs,tailSurvivingClasses:atEnd,
  oldSurvivingClasses:oldAtEnd,rows}));
