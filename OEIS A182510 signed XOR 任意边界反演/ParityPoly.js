// Independent packed right-shift adjoint fold for true dyadic boundary parity.
const K=Number(process.argv[1]),t0=Date.now();
const crypto=require("crypto"),mask=n=>(1n<<BigInt(n))-1n,bit=(x,n)=>Number((x>>BigInt(n))&1n);
function rep(x,p,L){for(let s=p;s<L;s*=2)x|=x<<BigInt(s);return x&mask(L);}
const patt=a=>a.reduce((x,b,i)=>x|(BigInt(b)<<BigInt(i)),0n);
const par4=[0,1,1,0,1,0,0,1,1,0,0,1,0,1,1,0];
function parity(x){let v=0;for(let c of x.toString(16))v^=par4[parseInt(c,16)];return v;}
function prefParity(x,Q,n){const z=BigInt(n),qq=BigInt(Q),q=z/qq,r=Number(z%qq);return (Number(q&1n)*parity(x))^parity(x&mask(r));}
function rangeParity(x,Q,a,b){return prefParity(x,Q,a)^prefParity(x,Q,b);}
function invForward(D,L){
 const lim=mask(L);let v=(D^(D<<1n))&lim;
 for(let s=3;s<L;s*=2)v=(v^(v<<BigInt(s)))&lim;
 return v;
}
function invBackward(D,L){
 let v=D^(D>>1n);
 for(let s=3;s<L;s*=2)v^=v>>BigInt(s);
 return v;
}
const rot=(a,s,L)=>(a>>BigInt(s))|((a&mask(s))<<BigInt(L-s));
const carry=[0n];
function getcarry(k){
 while(carry.length<=k){
  const l=carry.length-1,M=2**l,P=3*M,L=2*P,C=rep(carry[l],P,L),E=rep(mask(M)<<BigInt(M),2*M,L),B=invForward(C^E,L),X=(B<<2n)&mask(L),Y=((B<<1n)^E)&mask(L);
  carry.push(((X&C)|(X&~Y)|(C&~Y))&mask(L));
 }
 return carry[k];
}
const ss=[],records=[];
function weighted(k,w,Q){
 let acc=0,depth=0,maxq=0;
 while(k>0){
  const l=k-1,M=1n<<BigInt(l),P=3n*M;
  if(P%BigInt(2*Q)!==0n)break;
  const s=ss[l],a=rep(patt([s[1],s[2],s[0]]),3,Q),d=rep(patt([1^s[2],1^s[0],1^s[1]]),3,Q),u=w&a,v=w&d;
  const t=rot(u,1,Q)^rot(v,2,Q),QQ0=2*Q,tp=invBackward(rep(t,Q,QQ0),QQ0); let QQ=QQ0;
  if(tp&3n)throw Error('periodic adjoint boundary');
  if(P%BigInt(QQ)!==0n)throw Error("period");
  acc^=((bit(u,0)^bit(v,1))*s[2])^(bit(v,0)*s[1]);
  acc^=rangeParity(u,Q,M,2n*M)^rangeParity(w&a&~d,Q,0n,P)^rangeParity(tp,QQ,M,2n*M);
  w=rep(w&(a^d),Q,QQ)^tp;
  while(QQ>3&&(w&mask(QQ/2))===(w>>BigInt(QQ/2))){QQ/=2;w&=mask(QQ);}
  Q=QQ;k=l;depth++;maxq=Math.max(maxq,Math.log2(Q/3));
  let bd=1;while(bd<depth+1)bd*=2;if(Q>3*bd)throw Error('polynomial degree bound');
  if(w===0n)return [acc,0,maxq];
 }
 const P=3*2**k;if(P%Q!==0)throw Error("base");
 return [acc^parity(getcarry(k)&rep(w,Q,P)),k,maxq];
}
for(let k=0;k<=K;k++){
 let M=1n<<BigInt(k),[A,fA,qA]=weighted(k,5n,3),[B,fB,qB]=weighted(k,3n,3);
 A^=rangeParity(5n,3,M,2n*M)^1;B^=rangeParity(3n,3,M,2n*M);
 const s=[A,B,A^B^1];ss.push(s);records.push([k,s,fA,fB,Math.max(qA,qB)]);
 if(k<=48||k%32===0||k===K)console.log("K",k,"s",JSON.stringify(s),"directFloor",fA,fB,"maxq",Math.max(qA,qB),"carryCache",carry.length,"elapsedMs",Date.now()-t0);
}
console.log("SUMMARY",K,"maxDirectFloor",Math.max(...records.map(r=>Math.max(r[2],r[3]))),"maxq",Math.max(...records.map(r=>r[4])),"sha",crypto.createHash("sha256").update(JSON.stringify(records)).digest("hex"),"EXIT_OK",Date.now()-t0);
const allone=records.filter(r=>r[0]>=21&&r[1].every(x=>x===1)).map(r=>r[0]);
console.log('ALLONE_HIGH',allone.length,JSON.stringify(allone));
console.log('TRIPLES',records.map(r=>String(r[1][0]+2*r[1][1]+4*r[1][2])).join(''));
// Independent signed BigInt literal recurrence through k<=24.
const V=Math.min(K,24),limit=3*2**V+1;let x=0n,y=1n,k=0,P=3,done=0;
for(let n=2;n<=limit;n++){
 let z=(y^BigInt(n))-x;x=y;y=z;
 if(n===P+1){
  const M=1n<<BigInt(k);
  if(x%M!==0n||(y-1n)%M!==0n)throw Error("boundary divisibility");
  if(Number((x/M)&1n)!==ss[k][0]||Number(((y-1n)/M)&1n)!==ss[k][1])throw Error("actual "+k);
  done++;k++;P*=2;
 }
}
console.log("LITERAL_BOUNDARIES",done,"through k",V,"EXIT_OK",Date.now()-t0);
