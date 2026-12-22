"use strict";
const fs=require("node:fs"), raw=fs.readFileSync(0), n=raw.readUInt32LE(0),
      {d,l,p,states}=JSON.parse(raw.subarray(4,4+n));
function check(b,what){if(!b)throw Error(what);}
check(d===91 && p===174240 && l===60849 && states.length>=4,"unexpected lower input");
const V=Array.from({length:4},()=>new Int32Array(p));
const S=states.map(a=>Int32Array.from(a));
for(let t=0;t<p;t++)for(let w=0;w<4;w++) V[w][t]=raw.readInt32LE(4+n+16*t+4*w);
const q=2932459200, cycles=q/p;
check(Number.isSafeInteger(cycles),"cycle phase mismatch");
const hlo=-131072,hhi=65535;  // relative displacements -47...47 in center-64 mask
const H=95;
const first=new Int16Array(H), slot=new Int16Array(H), bits=[0,1];
let top=0, start, dep, flags;
const X=Array.from({length:4},(_,r)=>Int32Array.from(S[r]));
function take(r){
 // Used only while preparing the initial symbolic anchor, one lower phase.
 // The row update in the hot loop below is deliberately separate and literal.
 let u0=~(X[r][0]|w0),u1=~(X[r][1]|w1),u2=~(X[r][2]|w2),u3=~(X[r][3]|w3);
 if(u0){const b=u0&-u0;X[r][0]|=b;w0|=b;}
 else if(u1){const b=u1&-u1;X[r][1]|=b;w1|=b;}
 else if(u2){const b=u2&-u2;X[r][2]|=b;w2|=b;}
 else if(u3){const b=u3&-u3;X[r][3]|=b;w3|=b;}
 else check(false,"upper boundary in initial phase");
 check(X[r][0]&1,"lost lowest value in initial phase");
 X[r][0]=(X[r][0]>>>1)|(X[r][1]<<31);
 X[r][1]=(X[r][1]>>>1)|(X[r][2]<<31);
 X[r][2]=(X[r][2]>>>1)|(X[r][3]<<31);
 X[r][3]>>>=1;
}
let w0,w1,w2,w3;
for(let i=0;i<p;i++){
 w0=V[0][i];w1=V[1][i];w2=V[2][i];w3=V[3][i];
 for(let r=0;r<4;r++)take(r);
}
const A=l+p;
for(let r=2;r<=3;r++){
 check((X[r][0]&131071)===131071 && (X[r][3]>>>16)===0,"symbolic state outside band unsupported");
}
for(let j=0;j<H;j++){
 const a=(X[2][(j+17)>>>5]>>>((j+17)&31))&1;
 const b=(X[3][(j+17)>>>5]>>>((j+17)&31))&1;
 if(a===b)first[j]=-a;
 else{ first[j]=bits.length; bits.push(a); }
 slot[j]=first[j];
}
const L=bits.length;
flags = new Uint8Array(L*L);
const proved={"R":1008,"periodBound":2955918873600,"cycles":[[1,1],[1,1],[8,8],[6,2],[16,16],[18,18],[14,14],[8,8],[2,2],[1,1],[18,18],[1,1]],"bits":[0,1,0,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,0,1,1,1,1,0,0,1,1,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,1,0,0,1,0,0,0],"F":[0,1,9,34,62,7,28,33,63,66,21,77,93,3,44,72,29,22,64,82,8,11,30,23,71,50,27,58,89,91,85,6,51,88,59,24,92,60,83,48,32,35,65,56,86,87,15,84,55,80,16,53,74,79,17,20,67,31,47,49,90,26,75,68,18,36,54,57,76,69,25,4,73,12,43,45,39,52,5,42,13,70,46,14,37,2,78,81,19,10,40,41,61,38]};
const trace=[];
const prime=[];
for(let i=2,u=proved.periodBound;i<=u;i++)if(u%i===0){prime.push(i);while(u%i===0)u/=i;}
for(const b of [0,...prime])for(let t=0;t<512;t++)trace.push([b?(proved.periodBound/b+t)%q:t,b,t,null]);
trace.sort((a,b)=>a[0]-b[0]);
let ptr=0;
const s10=X[0][0],s11=X[0][1],s12=X[0][2],s13=X[0][3],
      s20=X[1][0],s21=X[1][1],s22=X[1][2],s23=X[1][3];
let x0=s10,x1=s11,x2=s12,x3=s13,y0=s20,y1=s21,y2=s22,y3=s23;
console.log({A,q,cycles,symbols:L,prime,lowerMasks:[...X[0],...X[1]],upperMasks:[...X[2],...X[3]]});
check(JSON.stringify(bits)===JSON.stringify(proved.bits),"seed does not match certified phase map");
outer: for(let phase=0;phase<cycles;phase++){
 if(phase%1000===0)console.log("completed symbolic phases",phase,"of",cycles);
 const pos=phase*p;
 for(let t=0;t<p;t++){
  w0=V[0][t];w1=V[1][t];w2=V[2][t];w3=V[3][t];
  let u=~(x0|w0), bit, dy;
  if(u){bit=u&-u;x0|=bit;w0|=bit;}
  else if(u=~(x1|w1)){bit=u&-u;x1|=bit;w1|=bit;}
  else if(u=~(x2|w2)){bit=u&-u;x2|=bit;w2|=bit;}
  else if(u=~(x3|w3)){bit=u&-u;x3|=bit;w3|=bit;}
  else throw Error("lower row 91 exceeds window");
  u=~(y0|w0);
  if(u){bit=u&-u;y0|=bit;w0|=bit;dy=-33-Math.clz32(bit);}
  else if(u=~(y1|w1)){bit=u&-u;y1|=bit;w1|=bit;dy=-1-Math.clz32(bit);}
  else if(u=~(y2|w2)){bit=u&-u;y2|=bit;w2|=bit;dy=31-Math.clz32(bit);}
  else if(u=~(y3|w3)){bit=u&-u;y3|=bit;w3|=bit;dy=63-Math.clz32(bit);}
  else throw Error("lower row 92 exceeds window");
  if(!((x0&y0)&1))throw Error("lost lower used bit");
  x0=(x0>>>1)|(x1<<31);x1=(x1>>>1)|(x2<<31);x2=(x2>>>1)|(x3<<31);x3>>>=1;
  y0=(y0>>>1)|(y1<<31);y1=(y1>>>1)|(y2<<31);y2=(y2>>>1)|(y3<<31);y3>>>=1;
  if((w0&~hlo)!==0 || (w3&~hhi)!==0)throw Error("lower aggregate outside target band at "+(A+pos+t));
  // Initially the target has 95 slots, and lower rows have placed 93 distinct numbers.
  // Find the first and last holes; if they coincide there are not two.
  const z0=hlo^w0,z1=~w1,z2=~w2,z3=hhi^w3;
  let j,k;
  if(z0)j=31-Math.clz32(z0&-z0)-17;
  else if(z1)j=63-Math.clz32(z1&-z1)-17;
  else if(z2)j=95-Math.clz32(z2&-z2)-17;
  else if(z3)j=127-Math.clz32(z3&-z3)-17;
  else throw Error("no holes");
  if(z3)k=127-Math.clz32(z3)-17;
  else if(z2)k=95-Math.clz32(z2)-17;
  else if(z1)k=63-Math.clz32(z1)-17;
  else k=31-Math.clz32(z0)-17;
  if(j>=k)throw Error("not two holes");
  const jl=j, kl=k;
  j+=top; if(j>=H)j-=H;
  k+=top; if(k>=H)k-=H;
  const a=slot[j], b=slot[k];
  while(ptr<trace.length && pos+t===trace[ptr][0]){
    trace[ptr++][3]=[jl,kl,a===-2?0:a];
  }
  if(ptr===trace.length)break outer;
  if(a===-1 || b===-1)throw Error("occupied hole at "+(A+pos+t));
  // -1 both, 0 fresh, -2 second row used, 1 first row used, >=2 symbol.
  if(a===0){
   slot[j]=1;
   if(b===0)slot[k]=-2;
   else {flags[b===-2?0:b]=1;slot[k]=-1;}
  } else {
   slot[j]=-1;
   if(b===0)slot[k]=a;
   else {flags[(a===-2?0:a)*L+(b===-2?0:b)]=1;slot[k]=-1;}
  }
  if(slot[top]!==-1)throw Error("symbolic shift drops an unused slot at "+(A+pos+t));
  slot[top]=0;
  if(++top===H)top=0;
 }
}

check(ptr===trace.length,"missing symbolic witness samples");
function v(n,r,opt){
 let shard=Math.floor(n/q);
 let [j,k,a]=opt;
 while(shard--)a=proved.F[a];
 return (proved.bits[a]===r?k:j)-47;
}
const D=new Map(trace.map(([c,b,t,v])=>[b*512+t,v]));
for(const r of [1,0]){
 const wit=[];
 for(const b of prime){
  let off=0;
  const shift=proved.periodBound/b;
  while(off<512&&v(off,r,D.get(off))===v(shift+off,r,D.get(b*512+off)))off++;
  check(off<512,"sparse shortest-period witness not found for row "+(94-r)+" divisor "+b);
  wit.push([b,off,v(off,r,D.get(off)),v(shift+off,r,D.get(b*512+off))]);
 }
 console.log("exact minimum",94-r,proved.periodBound,wit);
}
