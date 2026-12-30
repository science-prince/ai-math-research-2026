// Independent exact signed BigInt period-aware bit-parallel lift.
const args=process.argv.slice(1),N=Number(args[0]),W=Number(args[1]||Math.max(1,(BigInt(N)*(BigInt(N)+1n)/2n).toString(2).length)),mode=args[2]||"";
const crypto=require("crypto"),L=N+1,known=[0,6,11,23,36,42,48,54].filter(n=>n<=N);
let a=0n,b=0n,small=[];
for(let n=0;n<=Math.min(N,54);n++){let c=(b^BigInt(n))-a;a=b;b=c;if(b===0n)small.push(n);}
if(JSON.stringify(small)!==JSON.stringify(known))throw Error("known");
const expected=known.reduce((z,n)=>z|(1n<<BigInt(n)),0n);
const mask=n=>(1n<<BigInt(n))-1n;
function repeat(word,span,len){
 // Product with a block geometric series, doubling without scalar-index operations.
 for(let s=span;s<len;s*=2)word|=word<<BigInt(s);
 return word&mask(len);
}
function E(k,len){
 const m=2**k;
 if(m>=len)return 0n;
 // Geometric-series formula, independent of the Python E construction.
 const w=2*m*Math.ceil(len/(2*m));
 return ((mask(w)/((1n<<BigInt(m))+1n))<<BigInt(m))&mask(len);
}
function count(v){let c=0;for(const x of v.toString(16))c+=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][parseInt(x,16)];return c;}
function positions(v,cap=200){let out=[];while(v&&out.length<cap){const l=v&-v;out.push(l.toString(2).length-1);v-=l;}return out;}
const ref=new Map([[-2,0n],[-1,0n]]);
if(mode==="audit"){
 if(N>20000)throw Error("audit scope");
 for(let n=0;n<=N;n++)ref.set(n,(ref.get(n-1)^BigInt(n))-ref.get(n-2));
}
let len=Math.min(3,L),C=0n,Z=mask(len),exact=false,records=[],used=0,start=Date.now();
for(let k=0;k<W;k++){
 let newlen=Math.min(len*2,L),lim=mask(newlen),e=E(k,newlen);
 C=repeat(C,len,newlen);Z=repeat(Z,len,newlen);
 let d=C^e,B=(d^(d<<1n))&lim;
 for(let s=3;s<newlen;s*=2)B=(B^(B<<BigInt(s)))&lim;
 let x=(B<<2n)&lim,y=((B<<1n)^e)&lim;
 // Equivalent majority borrow, written in its three pair terms.
 C=((x&C)|(x&~y)|(C&~y))&lim;
 Z&=~B;len=newlen;used=k+1;
 if(mode==="audit"){
  let rb=0n,rc=0n,rz=0n,m=1n<<BigInt(k+1),mod=(a)=>((a%m)+m)%m;
  for(let n=0;n<len;n++){
   let v=ref.get(n),bit=(v>>BigInt(k))&1n;
   let r0=mod(ref.get(n-2)),r1=mod(ref.get(n-1)),r2=mod(v),raw=(r1^(BigInt(n)%m))-r0,borrow=(r2-raw)/m;
   if(borrow!==0n&&borrow!==1n)throw Error("borrow");
   rb|=bit<<BigInt(n);rc|=borrow<<BigInt(n);if(r2===0n)rz|=1n<<BigInt(n);
  }
  if(B!==rb||C!==rc||Z!==rz)throw Error("audit "+k);
 }
 const c=count(Z);records.push([k,len,c]);
 if(k<8||k%8===7||len===L)console.log("BIT",k,"stored",len,"modZeros",c,"elapsedMs",Date.now()-start);
 if(len===L&&Z===expected){exact=true;console.log("SIEVE_EXACT",used,"bits","elapsedMs",Date.now()-start);break;}
}
if(!exact)exact=len===L&&(1n<<BigInt(W))>BigInt(N)*(BigInt(N)+1n)/2n;
let zeros=positions(Z),num=count(Z);
console.log("SUMMARY",N,used,len,num,"EXACT",exact,"zeros",JSON.stringify(zeros),"elapsedMs",Date.now()-start,"traceSHA",crypto.createHash("sha256").update(JSON.stringify(records)).digest("hex"));
if(mode==="audit"||mode==="verify"){
 let tm=Date.now(),a=0n,b=0n,check=[];
 for(let n=0;n<=N;n++){let c=(b^BigInt(n))-a;a=b;b=c;if(b===0n)check.push(n);}
 if(!exact||num!==check.length||JSON.stringify(zeros)!==JSON.stringify(check))throw Error("literal");
 console.log("LITERAL_COMPARE",check.length,"elapsedMs",Date.now()-tm,"EXIT_OK");
 if(mode==="audit")console.log("FULL_BIT_AND_BORROW_AUDIT",records.length,"levels","EXIT_OK");
}
