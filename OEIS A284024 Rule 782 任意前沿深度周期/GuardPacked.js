// Whole-board packed BigInt, independent of row-bit Python.
// One extra guard column on each side: no row wrapping of live sites through N.
const N=+process.argv[1], W=BigInt(2*N+5), O=BigInt(N+2), center=O*W+O;
let c=1n<<center;let guards={},switches={},fail=[],clockfail=[];
const offsets=[[4,4],[5,3],[6,2],[5,1],[4,3],[5,2],[1,0]].map(([x,y])=>1n<<(center+BigInt(x)+W*BigInt(y)));
const bits=()=>offsets.map(x=>c&x?1:0);
let start=Date.now();
for(let t=0;t<=N;t++){
 if(t>=27){
  const [a,b,d,l,x,y,u]=bits();
  if(t%2===0&&t>=28){const k=[a,b,d,l].join('');guards[k]=(guards[k]||0)+1;if(a===b&&a+d+l>1)fail.push(t);}
  if(t%2){const k=[x,y].join('');switches[k]=(switches[k]||0)+1;}
  if(u!==Number(t%4===1||t%4===2))clockfail.push(t);
 }
 if(t===N)break;
 const e=c>>1n,w=c<<1n,n=c>>W,s=c<<W;
 c=((e^w)&~(n|s))|((n^s)&~(e|w))|(e&w&n&s)|(c&~(e|w|n|s));
}
console.log(JSON.stringify({N,guards,switches,fail,clockfail,elapsedMs:Date.now()-start}));