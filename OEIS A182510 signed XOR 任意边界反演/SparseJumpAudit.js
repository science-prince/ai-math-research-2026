
const t0=Date.now(), ref=new Map([[-2,0n],[-1,0n],[0,0n],[1,1n]]);
for(let n=2;n<=38;n++)ref.set(n,(ref.get(n-1)^BigInt(n))-ref.get(n-2));
for(let n=-3;n>=-13;n--)ref.set(n,(ref.get(n+1)^BigInt(n+2))-ref.get(n+2));
const req=new Map(), meta=[], offs=[-13,-10,-7,-4,-2,-1,0,1,2,4,5,8,11,14,17,20,21,23,24,26,27,29,30,32,33,35,36,38];
for(let k=7;k<=13;k++)for(let u=1;u<64;u+=2){
 const B=3*(2**k)*u;
 meta.push([k,u,B]);
 for(const j of offs)req.set(B+j,null);
}
const top=Math.max(...req.keys());let x=0n,y=0n;
for(let n=0;n<=top;n++){
 const z=(y^BigInt(n))-x;x=y;y=z;
 if(req.has(n))req.set(n,y);
}
let zero=[0,0,0],hits=[0,0,0],phase2Strand=0;
function DByBits(z,N){
 let w=z^N,bit=1n;
 if(!w)return -2n*N;
 while(!(w&bit))bit*=2n;
 return -2n*(N&(bit-1n))+2n*(N&bit);
}
function image(N){
 const out=new Set([-2n*N]);
 for(let bit=1n;bit<=N;bit*=2n)out.add(-2n*(N&(bit-1n))+2n*(N&bit));
 return out;
}
for(const [k,u,B] of meta){
 const M=1n<<BigInt(k),N=3n*BigInt(u),W=new Map();
 for(const j of offs){
  const dx=req.get(B+j)-ref.get(j);
  if(dx%M)throw new Error('low remainder');
  W.set(j,dx/M);
 }
 const checks=[[-2,4,2],[-13,38,36],[36,21,23]];
 for(let i=0;i<checks.length;i++){
  const [t,a,b]=checks[i];
  const direct=req.get(B+t)===0n, half=W.get(a)===DByBits(W.get(b),N);
  if(direct!==half)throw new Error('genuine sparse equivalence');
  if(direct)zero[i]++;
  if(image(N).has(W.get(a)))hits[i]++;
 }
 for(let j=-10;j<=35;j+=3){
  if((W.get(-13)===0n)!==(W.get(j)===0n))throw new Error('genuine 3-strand');
  phase2Strand++;
 }
 if((W.get(36)===0n)!==(W.get(24)===0n))throw new Error('genuine shortened 36');
}
let cases=0;
for(let h=1n;h<=80n;h++){
 const N=(1n<<h)-1n;
 for(const zz of [0n,N,-1n,-N,1n,2n,-(1n<<100n),1n<<100n]){
  const F0=z=>z^N,F1=z=>-((-z)^N);
  if(F1(F0(zz))-zz!==DByBits(zz,N)||![2n,-2n*N].includes(DByBits(zz,N)))throw new Error('signed Mersenne target');
  cases++;
 }
}
console.log('INDEPENDENT_SPARSE_JS boundaries',meta.length,'literal probes',req.size,'through',top,
'zero counts',zero,'sparse hits',hits,'strandChecks',phase2Strand,'large signed Mersenne',cases,
'seconds',(Date.now()-t0)/1000);
