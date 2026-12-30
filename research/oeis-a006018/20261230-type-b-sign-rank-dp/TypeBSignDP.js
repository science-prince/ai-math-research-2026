"use strict";
const assert=require("node:assert/strict");
const mod=(x,m)=>(x%m+m)%m;
const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
const bit=(x,j)=>(x>>j)&1;
function lift(next,prev,maxgap,per){
 const cyc=new Int16Array(per);cyc.fill(-1);const ht=new Int32Array(per),wind=[];
 for(let r=0;r<per;r++)if(cyc[r]<0){
  let id=wind.length,x=r,j=r;
  do{assert(cyc[j]<0);cyc[j]=id;ht[j]=Math.floor(x/per);let y=next(x);assert(y>x&&prev(y)===x);x=y;j=mod(x,per);}while(j!==r);
  assert((x-r)%per===0);wind.push((x-r)/per);
 }
 const offset=[];let total=0;for(let w of wind){offset.push(total);total+=w;}
 const identifier=x=>{let r=mod(x,per),i=cyc[r];return offset[i]+mod(Math.floor(x/per)-ht[r],wind[i]);};
 const map=new Int16Array(total);map.fill(-1);const reps=[];
 for(let x=-maxgap;x<0;x++)if(next(x)>=0){let id=identifier(x);assert(map[id]===-1);map[id]=reps.length;reps.push(x);}
 assert(reps.length===total);
 const lab=x=>{let i=map[identifier(x)];assert(i>=0);return i;};
 let ord=wind.reduce(lcm,1);
 return {lab,reps,ord,shift:reps.map(x=>lab(x+per))};
}
function activeSets(F,d,per,parity){const T=x=>F(x+d),Ti=x=>F(x)-d;
 let v=lift(T,Ti,2*d,per),n=v.reps.length;assert(n===d&&n<=15);
 let Q=per*v.ord,adj=new Uint16Array(n);
 for(let x=0;x<Q;x++){const j=v.lab(x),h=v.lab(F(x));assert(j!==h);adj[j]|=1<<h;adj[h]|=1<<j;}
 let sets=[];
 function rec(j,A,block,pc){if(j===n){if(pc%2===parity)sets.push(A);return;}rec(j+1,A,block,pc);if(!(block&(1<<j)))rec(j+1,A|(1<<j),block|adj[j],pc+1);}
 rec(0,0,0,0);
 return {v,Q,sets,adj};
}
function cross(H,maxgap){let c=0;for(let x=-maxgap;x<0;x++)if(H(x)>=0)c++;return c;}
function pop(A){let n=0;while(A){A&=A-1;n++;}return n;}
function periodic(fn,P){const d=new Int16Array(P);for(let i=0;i<P;i++)d[i]=fn(i)-i;return x=>x+d[mod(x,P)];}

const bit2=(x,j)=>(x>>>j)&1;
function analyse(m,b,A,first){
 const d=m+1,S=m+2,W=2*m,Q=W*d;
 const f=x=>{let r=mod(x,W);return bit2(b,r%m)^(r>=m?1:0);};
 const F=x=>f(x)?x+m:x-m;
 const O=x=>bit2(A,first.v.lab(x));
 const N=periodic(x=>O(x)?F(x):x+d,Q),V=periodic(x=>O(x-d)?F(x):x-d,Q);
 const K=d-pop(A),rank=new Int32Array(Q+1);
 const neg=x=>O(x)&&F(x)<x?1:0;
 for(let x=0;x<Q;x++){let dx=1-neg(x)-neg(x+d);assert(dx===0||dx===1);rank[x+1]=rank[x]+dx;}
 const inc=rank[Q];assert(inc===W*K);
 const rr=x=>rank[mod(x,Q)]+Math.floor(x/Q)*inc;
 const lab=lift(x=>N(N(x)),x=>V(V(x)),2*d,Q);
 assert(lab.reps.length===2*K&&lab.ord===1);
 const map=new Int16Array(2*K);map.fill(-1);let back=map.slice(),drifts=[0,0,0,0];
 for(let x=0;x<Q;x++){const i=mod(rr(x),2*K),j=lab.lab(x);if(map[i]>=0)assert(map[i]===j);if(back[j]>=0)assert(back[j]===i);map[i]=j;back[j]=i;
 let delta=rr(x+S)-rr(x)-K;assert(delta>=-1&&delta<=2);drifts[delta+1]++;
 assert(mod(rr(N(x))-rr(x),2*K)===K);}
 assert(map.every(x=>x>=0)&&back.every(x=>x>=0));
 let unary=Array.from({length:K},()=>[0,0]),cost=Array.from({length:K},()=>Array.from({length:K},()=>[0,0])),C0=0,forcedZero=0;
 const sign=x=>N(x)>x===V(x)>x?{v:-1,b:+(N(x)>x)}:{v:mod(rr(x),K),b:mod(Math.floor(rr(x)/K),2)};
 for(let x=0;x<Q;x++){let a=sign(x),b=sign(x+S),c=a.b^b.b;
  if(a.v===b.v){C0+=c;if(a.v>=0&&rr(x+S)-rr(x)-K===0){assert(c===1);forcedZero++;}}
  else if(a.v<0||b.v<0){let j=Math.max(a.v,b.v);unary[j][0]+=c;unary[j][1]+=1-c;}
  else{let i=Math.min(a.v,b.v),j=Math.max(a.v,b.v);assert(j-i<=2||j-i>=K-2);cost[i][j][0]+=c;cost[i][j][1]+=1-c;}
 }
 const Fbase=x=>(mod(Math.floor(rr(x)/K),2)?N(x):V(x));
 let target=(cross(Fbase,d)%2)^1;
 function solve(parity){
  if(K<=4){let best=Infinity;for(let z=0;z<(1<<K);z++){if(parity!==null&&pop(z)%2!==parity)continue;let v=C0;for(let i=0;i<K;i++){v+=unary[i][bit2(z,i)];for(let j=i+1;j<K;j++)v+=cost[i][j][bit2(z,i)^bit2(z,j)];}best=Math.min(best,v);}return best;}
  let best=Infinity;
  for(let a=0;a<2;a++)for(let b=0;b<2;b++){
   let dp=new Float64Array(8);dp.fill(Infinity);dp[4*a+2*b+(a^b)]=C0+unary[0][a]+unary[1][b]+cost[0][1][a^b];
   for(let i=2;i<K;i++){let nd=new Float64Array(8);nd.fill(Infinity);
    for(let st=0;st<8;st++){let x=st>>2,y=(st>>1)&1,p=st&1;for(let z=0;z<2;z++){let ix=4*y+2*z+(p^z),v=dp[st]+unary[i][z]+cost[i-1][i][y^z]+cost[i-2][i][x^z];if(v<nd[ix])nd[ix]=v;}}
    dp=nd;
   }
   for(let st=0;st<8;st++){let x=st>>2,y=(st>>1)&1,p=st&1;if(parity!==null&&p!==parity)continue;
    let v=dp[st]+cost[0][K-1][a^y]+cost[0][K-2][a^x]+cost[1][K-1][b^y];best=Math.min(best,v);}
  }
  return best;
 }
 // Independent brute orientation via direct cut-winding class labels, not rank variables.
 let pair=lab.reps.map(x=>lab.lab(N(x))),path=new Int8Array(2*K),n=0;
 for(let j=0;j<2*K;j++)if(j<pair[j]){path[j]=n+1;path[pair[j]]=-(n+1);n++;}assert(n===K);
 let minAll=Infinity,minSync=Infinity,synCount=0,word=new Uint8Array(Q);
 for(let B=0;B<(1<<K);B++){
  const F3=x=>{let j=path[lab.lab(x)];return (j>0)===!!bit2(B,Math.abs(j)-1)?N(x):V(x);};
  // Verify actual F3 sign and crossing; lower third complement opposite parity.
  for(let x=0;x<Q;x++)word[x]=+(F3(x)>x);
  let M=0;for(let x=0;x<Q;x++)M+=word[x]!==word[mod(x+S,Q)];
  minAll=Math.min(minAll,M);
  if(cross(F3,d)%2){minSync=Math.min(minSync,M);synCount++;}
 }
 assert(solve(null)===minAll&&solve(target)===minSync&&synCount===1<<(K-1));
 return {m,b,A,K,drifts,forcedZero,C0,parityTarget:target,minAll,minSync,synCount};
}
for(let m of [4,8]){
 let rows=[],counts={};
 for(let b=0;b<(1<<m);b++){
  const f=x=>{let r=mod(x,2*m);return bit2(b,r%m)^(r>=m?1:0);},F=x=>f(x)?x+m:x-m,E=x=>2*x-F(x),d=m+1;
  if(cross(E,m)%2)continue;let u=activeSets(F,d,2*m,0);
  for(let A of u.sets)if(A){let O=x=>bit2(A,u.v.lab(x)),G=x=>O(x)?x+d:O(x-d)?x-d:F(x);if(cross(G,d)%2)continue;let K=d-pop(A);if(m===8&&(counts[K]||0)>=16)continue;rows.push(analyse(m,b,A,u));counts[K]=(counts[K]||0)+1;}
  if(m===8&&counts[5]===16&&counts[7]===16)break;
 }
 let crypto=require("node:crypto");console.log(JSON.stringify({m,rows:rows.length,KCounts:counts,bruteConfigurations:rows.reduce((s,x)=>s+2**x.K,0),syncConfigurations:rows.reduce((s,x)=>s+x.synCount,0),allMatches:true,recordSHA:crypto.createHash("sha256").update(rows.map(JSON.stringify).join("\n")+"\n").digest("hex"),minExample:rows[0],maxGapExample:rows.reduce((a,b)=>b.minSync-b.C0>a.minSync-a.C0?b:a,rows[0])}));
 for(let row of rows)console.log(JSON.stringify(row));
}
