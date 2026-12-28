"use strict";
const crypto = require("node:crypto");
const acceptedUp=[];
const k=Number(process.argv[2]??6), n=Number(process.argv[3]??(3*k+1));
if(k<2||k>6||n<k)throw Error("bounded solver parameter");
function C(n,k){if(k<0||k>n)return 0n;k=Math.min(k,n-k);let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a;}
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
const v=2**k, Q=3**k, all=(1n<<BigInt(v))-1n;
const bit=Array.from({length:v},(_,j)=>1n<<BigInt(j)), index=new Map(bit.map((b,j)=>[b,j]));
const pcount=Array.from({length:v},(_,j)=>j.toString(2).split("1").length-1);
const low=Math.max(0,Math.ceil(k/2)-1),M=Number(C(k,Math.floor(k/2)));
let D=1n;const den=[],weights=[];for(let j=low;j<k;j++){den[j]=C(n-j,k-j);D=D/gcd(D,den[j])*den[j];}
let conserv=0n;const cap=Array(v);
for(let j=low;j<k;j++){weights[j]=D/den[j];conserv+=C(k,j)*C(j,Math.floor(j/2))*weights[j];}
for(let i=0;i<v;i++)cap[i]=Number(C(pcount[i],Math.floor(pcount[i]/2)));
const min=Math.max(0,M-Number((conserv+D-1n)/D)+1);
const allMasks=[],faces=[];
for(let q=0;q<Q;q++){
 let qq=q,a=0,b=0;const ps=[];
 for(let i=0;i<k;i++){
  const j=qq%3;qq=Math.floor(qq/3);
  if(j!==0)b|=1<<i;if(j===1)a|=1<<i;
  if(j!==2)ps.push(q+(2-j)*3**i);
 }
 let m=0n;
 for(let x=0;x<v;x++)if((a&x)===a&&(x&b)===x)m|=bit[x];
 allMasks.push(m);
 if(pcount[b]>=low&&pcount[b]<k)faces.push([m,b,ps]);
}
const up=[],cmp=[],plus=[];
for(let x=0;x<v;x++){
 let U=0n,Cm=0n,I=0n;
 for(let y=0;y<v;y++){
  if((x&y)===x)U|=bit[y];
  if((x&y)===x||(x&y)===y)Cm|=bit[y];
 }
 for(let j=0;j<k;j++)if(!(x&(1<<j)))I|=bit[x|(1<<j)];
 up.push(U);cmp.push(Cm);plus.push(I);
}
const qs=faces.map(([m,b,ps])=>[m,b,ps.map(q=>allMasks[q]&~m)]);
const counts=new Uint8Array(v);
let leaves=0, branches=0, testedK=0, tree=0, worstNonSat=null, truthVirtual=0n,maxDepth=0,sat=0n;
function countBits(x){let b=0;while(x){x&=x-1n;b++;}return b;}
function enough(x,need){for(let j=0;j<need;j++){if(!x)return false;x&=x-1n;}return true;}
function bound(on,off){
 const notOn=all^on;
 counts.fill(0);
 for(const [m,b,parents] of qs){
  if(counts[b]>=cap[b]||(m&off)!==0n)continue;
  let possible=true;
  for(const ex of parents)if((ex&notOn)===0n){possible=false;break;}
  if(possible)counts[b]++;
 }
 let W=0n;
 for(let b=0;b<v;b++)if(counts[b])W+=BigInt(counts[b])*weights[pcount[b]];
 return W;
}
function certify(on,off,q,depth){
 if(++tree>8000000)throw Error("explicit branch guard reached; incomplete");
 const L=bound(on,off), d=BigInt(M-q)*D;
 if(L<=d){
  const free=all^(on|off);const configs=1n<<BigInt(countBits(free));
  truthVirtual+=configs;
  if(q===M)sat+=configs;
  else{const gap=L-d;if(worstNonSat===null||gap>worstNonSat)worstNonSat=gap;}
  leaves++;maxDepth=Math.max(maxDepth,depth);return;
 }
 const free=all^(on|off);
 if(!free)throw Error("weighted inequality counterexample "+on.toString(16)+" q "+q);
 // Deterministic branching on highest rank, then smallest numerical vertex.
 let pivot=0n,best=-1;
 for(let rem=free;rem;){
  const l=rem&-rem;rem^=l;const rank=pcount[index.get(l)];
  if(rank>best){best=rank;pivot=l;}
 }
 branches++;certify(on|pivot,off,q,depth+1);certify(on,off|pivot,q,depth+1);
}
function dfs(can,q,U){
 if(!enough(can,Math.max(min-q,0)))return;
 if(q>=min){
  if(q>M)throw Error("unexpected antichain");
  testedK++;
  acceptedUp.push(U);
  const outside=all^U;
  let off=0n,j=outside;
  while(j){const l=j&-j;j^=l;if((plus[index.get(l)]&outside)===0n)off|=l;}
  certify(U,off,q,0);
 }
 while(can){
  const l=can&-can;can^=l;
  const j=index.get(l);dfs(can&~cmp[j],q+1,U|up[j]);
 }
}
dfs(all,0,0n);
acceptedUp.sort((a,b)=>a<b?-1:a>b?1:0);
const sha=crypto.createHash('sha256').update(acceptedUp.map(x=>x.toString(16).padStart(16,'0')).join('\n')+'\n').digest('hex');
console.log("K",k,"N",n,"M",M,"PRUNE_MIN_Q",min,"NEAR_MAX_ANTICHAINS",testedK,"UPSETS_SHA256",sha,"SCALE",D.toString(),
 "CONSERVATIVE_NUM",conserv.toString(),"BRANCHES",branches,"LEAVES",leaves,"MAX_BRANCH_DEPTH",maxDepth,
 "EXACT_CONFIGS_COVERED_SYMBOLICALLY",truthVirtual.toString(),"SATURATED",sat.toString(),
 "NON_SAT_MAX_BOUND_MINUS_DEFICIT_NUM",worstNonSat===null?null:worstNonSat.toString());
