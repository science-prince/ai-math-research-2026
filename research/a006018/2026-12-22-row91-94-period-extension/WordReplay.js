"use strict";
const fs=require("node:fs"), data=fs.readFileSync(0), n=data.readUInt32LE(0), meta=JSON.parse(data.subarray(4,4+n)), {d,l,p,states}=meta;
const in0=new Int32Array(p),in1=new Int32Array(p),in2=new Int32Array(p),in3=new Int32Array(p);
for(let i=0;i<p;i++){
 in0[i]=data.readInt32LE(4+n+16*i);
 in1[i]=data.readInt32LE(8+n+16*i);
 in2[i]=data.readInt32LE(12+n+16*i);
 in3[i]=data.readInt32LE(16+n+16*i);
}
const count=states.length,
    s0=new Int32Array(count), s1=new Int32Array(count), s2=new Int32Array(count), s3=new Int32Array(count),
    maps=Array.from({length:count+1},()=>new Map()),
    found=new Array(count+1).fill(null);
for(let i=0;i<count;i++) [s0[i],s1[i],s2[i],s3[i]]=states[i];
let lastDefect=-1, firstDefect=-1, tailDefects=0;
const rounds=d===85?43:count===1?375:count===2?24000:5300;
const periodCheck=d===85?5351976:count===1?65165760:null;
const pairCheck=periodCheck?Array.from({length:count},()=>new Int8Array(rounds*p)):null;
for (let phase=0;phase<rounds;++phase) {
 let key="";
 for(let row=0;row<count;row++) {
  let k=s0[row]+","+s1[row]+","+s2[row]+","+s3[row]; key+=k+";";
  if (found[row]===null) {
   if (maps[row].has(k)) {
    const st=maps[row].get(k);
    found[row]=[l+st*p, (phase-st)*p];
    console.log("state repeat",d+row,found[row],k);
   }else maps[row].set(k,phase);
  }
 }
 if(maps[count].has(key)){
  const st=maps[count].get(key);
  found[count]=[l+st*p, (phase-st)*p];
  console.log("all states repeat",found[count],key);
  break;
 }
 maps[count].set(key,phase);
 if(phase%1000===0)console.log("phase",phase,"d",d,"completed offsets",phase*p,"last band defect",lastDefect);
 for(let i=0;i<p;i++){
  let w0=in0[i], w1=in1[i], w2=in2[i], w3=in3[i];
  for(let row=0;row<count;row++){
   let a=s0[row], b=s1[row], c=s2[row], e=s3[row], v=~(a|w0), disp;
   if(v){let j=v&-v; a|=j; w0|=j; disp=-33-Math.clz32(j);}
   else if(v=~(b|w1)){let j=v&-v; b|=j; w1|=j; disp=-1-Math.clz32(j);}
   else if(v=~(c|w2)){let j=v&-v; c|=j; w2|=j; disp=31-Math.clz32(j);}
   else if(v=~(e|w3)){let j=v&-v; e|=j; w3|=j; disp=63-Math.clz32(j);}
   else throw Error("above exact window at "+[phase,i,row]);
   if(!(a&1))throw Error("dropped unused value at "+[phase,i,row]);
   s0[row]=(a>>>1)|(b<<31);
   s1[row]=(b>>>1)|(c<<31);
   s2[row]=(c>>>1)|(e<<31);
   s3[row]=e>>>1;
   if(pairCheck)pairCheck[row][phase*p+i]=disp;
  }
  if (d===85 && (w0!==(-1<<21) || w1!==-1 || w2!==-1 || w3!==4095))
   throw Error("two rows do not fill width-87 band");
  if (d===91 && count===4 && (w0!==(-1<<17) || w1!==-1 || w2!==-1 || w3!==65535)) {
    lastDefect=l+phase*p+i;
    if(firstDefect<0) firstDefect=lastDefect;
    tailDefects++;
  }
 }
}
if(pairCheck){
 for(let r=0;r<count;r++){
  if(!found[r] || found[r][1]!==periodCheck)throw Error("unexpected literal return period");
  const A=found[r][0]-l,p=found[r][1];
  const primes=[];
  for(let q=2,left=p;q<=left;q++)if(left%q===0){primes.push(q);while(left%q===0)left/=q;}
  const w=primes.map(q=>{
   const s=p/q;
   let j=0;
   while(j<p && pairCheck[r][A+j]===pairCheck[r][A+(s+j)%p])j++;
   if(j===p)throw Error("candidate period not minimal");
   return [q,j,pairCheck[r][A+j],pairCheck[r][A+(s+j)%p]];
  });
  console.log("literal minimum replay",d+r,p,w);
 }
}
console.log({found,firstDefect,lastDefect,tailDefects});