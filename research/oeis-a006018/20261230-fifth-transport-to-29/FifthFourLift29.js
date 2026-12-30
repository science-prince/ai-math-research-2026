"use strict";
const assert=require("node:assert/strict");
const anchors={"1":[127,["1","e","8","16","31"]],"2":[243,["45","ba","ea","117","3f8"]],"3":[6297,["203","dfc","46","17b9","1fbe"]],"4":[9655,["bed6","4129","f7","1ff88","36128"]],"5":[9655,["1d75","fe28a","1ff0a6","f49","25407c"]],"6":[8691,["9ffffd","600002","3fff19","c000ef","180cce6"]],"7":[34888,["9393fff","6dfe000","1f84cc10","46213ef","3b500001"]],"8":[580200,["affff29b","50000d64","101127cef","1feed8310","2ff7f6420"]],"9":[580200,["ffaa38004","55c7ffb","53267ffff","1acd980e00","3a7ffff0c1"]],"10":[76363,["39000096d6","c6ffff6929","ab216ffff","1f54de90980","1e697bff67f"]],"11":[196728,["435b0040002","fca4ffbfffc","bfffdec9453","100002136b2d","170000245db0"]],"12":[196728,["b8d64f","ffffef4529b0","15e1c5c02104f","a1e3b3ffcfb0","23bdbb6b"]],"13":[385201,["ba5f0fff4209","f45a1f584bff6","b337efa7bfdef","14cc8040000010","3feef1b3800000"]],"14":[868704,["12010000835a4e","edfeffff7ca5b1","158000017dd965","1ea7bfffe82269a","38767ffffffaf97"]],"15":[868704,["882000010378505","77dffffefc87afa","1ffffa9841da9427","2440de7be256bd8","3dbbf77ff5931306"]],"16":[3988138,["c883000000040b27","377cfffffffbf4d8","7d0004bfffff","1fffc001ffb400000","3002382e0000003a0"]],"17":[3988339,["100008032e25b3b","ffeffff7fcd1da4c4","680000000001ff400","197fffffffff000177","3ffd4eed6100e00a88"]],"18":[353912,["ec89b00017ab868aaf","137647ffa854797550","13a100800404000011d","c5efffffffbffffea2","3ffffffff83ffb08040"]],"19":[5926235,["30043b4ca8b1a767f7","fcffbc4b3574e589808","19347fffdfffff627239","fff90002000009d8542","4438300000000000886"]],"20":[464861,["1dcb80cae9bef","ffffffec2347f3516410","7c000012000810c4aac1","183fffffffff3ef3b553e","22ee0000000040238765d"]],"21":[2276015,["ffedb59fa888410000004","124a605777beffffffb","4f66d6d883dbf","1ffffffffb09829277c240","1cea10f3c200f80a000000"]],"22":[4097683,["865106a2c57b9b7","fffffff79aef95d3a84648","1fffff2e9c39ff150910820","80d567c600eaf6ef7df","2ff77ffbfbffff7f0e507b3"]],"23":[892502,["df4909bc490004000000046","20b6f643b6bedbeffffffb9","ac00000000412090affe34b","153fffffffb7dff7f5001cb4","2aaa8000004820006a93d999"]],"24":[5605184,["ffffffe17d934b7ea2244914","1e826cb4815ddbb6eb","1fffffecd4c36342288000008","133b3c9cbdd77fffff7","1007e7effffffffff5aa87e"]],"25":[5605481,["f258a0000000000000302fc7e","da75fffffffffffffcfd0381","42576fffffffffffdd5044e2","1fbda890084dd4000022afbb1d","3ffffffff7b22bea6b88b75220"]]};
Object.assign(anchors,{"26":[5605481,["f258a0000000000000302fc7e","da75fffffffffffffcfd0381","42576fffffffffffdd5044e2","1fbda890084dd4000022afbb1d","3ffffffff7b22bea6b88b75220"]],"27":[5605790,["4ac81cbfffffffffffffff5e8a","b537e34000000000000000a175","410000000000009ed7c72073f","1fbeffffffffffd3210838df8c0","c40170d666948ad5c30000002f"]],"28":[5606111,["112adfc42411b6ffeffffff","ffffeed5203bdbee490011e0410","49f56040d37ffffffffffe1fbed","1b62a9fbf2c80000000000000002","440000000000000d01a30e104ca"]],"29":[5606444,["a9a7ddffffffffffdd780b193fec","56582200000000002287f4e6c013","189b801b80000000000745b7c3be4","f647fe67ffffffffffcba4838402","37fffffdffeee4171c10aa5944099"]]});
let tracking=false,transitionMax=[],transitionViolations=[],capBits=[];
function step(q,m,mask,record){
 let birth=record?[]:null;
 for(let i=0;i<4;i++){
  let d=0;
  if(!(q[i]&1n)){
   for(let j=m;;j++){
    let bit=1n<<BigInt(j);
    if(!((q[i]|mask)&bit)){
     q[i]|=bit; mask|=bit; d=j; break;
    }
   }
   assert(d!==0);
   if(tracking){transitionMax[i]=Math.max(transitionMax[i],d);if(d>m+[0,1,1,2][i])transitionViolations[i]++;}
  }
  q[i] >>= 1n;
  if(record)birth.push(d);
 }
 return birth;
}
const gEq=(a,b)=>a.every((w,i)=>w===b[i]);
const mod=(x,m)=>(x%m+m)%m;
function check(k){
 const [J,ss]=anchors[k],u=ss.slice(0,4).map(x=>BigInt("0x"+x)),m=4*k,S=m+2,L=S+1;
 const lower=(1n<<BigInt(m))-1n;
 let q=u.slice(),p=q.slice(),span=1,elapsed=0,t=0;
 transitionMax=[0,0,0,0];transitionViolations=[0,0,0,0];capBits=[0,1,1,2].map(x=>1n<<BigInt(m+x));tracking=true;
 while(t<20000000){
   step(q,m,lower,false); t++;elapsed++;
   if(gEq(q,p))break;
   if(elapsed===span){p=q.slice();span*=2;elapsed=0;}
 }
 tracking=false;
 if(t===20000000){console.log(JSON.stringify({k,periodNotFoundThrough:t}));return;}
 const per=elapsed, tbl=new Uint8Array(4*per);
 for(let i=0;i<per;i++)tbl.set(step(q,m,lower,true),4*i);
 assert(gEq(q,p));
 const x=(i,j)=>tbl[4*mod(i,per)+j];
 const forPrev=new Uint8Array(per);
 const off=new Int8Array(per);
 for(let i=0;i<per;i++){
   for(let j=0;j<3;j++){
     const d=x(i,j);if(d){assert(d===m||d===m+1);forPrev[i] |= 1<<(d-m);}
   }
   assert(x(i,3)<=S);
  }
 for(let i=0;i<per;i++){
   let n=0;
   for(let d=m;d<S;d++){
     if(!(forPrev[i]&(1<<(d-m)))){off[i]=d;n++;}
     if(!(forPrev[mod(i-d,per)]&(1<<(d-m)))){off[i]=-d;n++;}
   }
   assert(n===1);
 }
 const F=i=>i+off[mod(i,per)];
 const live=i=>x(i,3)===S;
 const N=i=>live(i)?F(i):i+S;
 const U=i=>N(i)-L;
 const U4=i=>F(i)-S;
 let sum=0;
 for(let i=0;i<per;i++){
   assert(F(F(i))===i&&N(N(i))>i&&U(i)<i);
   assert(live(i)===live(U4(i)));
   if(live(i))sum+=i-U4(i);
 }
 assert(sum%per===0);
 const A=sum/per;
 assert(A>0&&A%2===1);
 const P=i=>live(i-S)?F(i):i-S;
 function labelize(nxt,prev,maxgap){
   // Periodic lift method: each cycle of the mod-per permutation has
   // winding w, splitting into w distinct genuinely bi-infinite strands.
   const cycle=new Int16Array(per); cycle.fill(-1);
   const height=new Int32Array(per),winding=[];
   for(let r=0;r<per;r++){
     if(cycle[r]!==-1)continue;
     const id=winding.length;
     let x=r,j=r;
     do{
       assert(cycle[j]===-1);cycle[j]=id;height[j]=Math.floor(x/per);
       x=nxt(x);j=mod(x,per);
     }while(j!==r);
     assert(x>r&&(x-r)%per===0);
     winding.push((x-r)/per);
   }
   function identifier(x){
      const r=mod(x,per),i=cycle[r],w=winding[i];
      return i+":"+mod(Math.floor(x/per)-height[r],w);
   }
   const map=new Map(),reps=[];
   for(let i=-maxgap;i<0;i++)if(nxt(i)>=0){
      const id=identifier(i);assert(!map.has(id));
      map.set(id,reps.length);reps.push(i);
   }
   assert(map.size===winding.reduce((a,b)=>a+b,0));
   return {reps,lab(x){const id=identifier(x);assert(map.has(id));return map.get(id);}};
 }
 const skip=labelize(i=>P(i+L),U,2*L);
 const orient=labelize(i=>N(N(i)),i=>P(P(i)),2*S);
 const K=skip.reps.length,M=orient.reps.length;
 assert(K===A+1&&M===2*(S-A));
 const shiftA=skip.reps.map(i=>skip.lab(i+per));
 const shiftB=orient.reps.map(i=>orient.lab(i+per));
 const partner=orient.reps.map(i=>orient.lab(N(i)));
 assert(partner.every((j,i)=>j!==i&&partner[j]===i));
 const incidence=new Float64Array(K*M); incidence.fill(-1);
 for(let i=0;i<per;i++){
    let a=skip.lab(i),b=orient.lab(i);
    let v=i;
    while(incidence[a*M+b]===-1){
      incidence[a*M+b]=v;a=shiftA[a];b=shiftB[b];v+=per;
    }
 }
 let impossible=0;const witness=[];
 for(let i=0;i<K;i++){
    let c=-1;
    for(let j=0;j<M;j++)if(incidence[i*M+j]>=0&&incidence[i*M+partner[j]]>=0){c=j;break;}
    if(c!==-1){impossible++;const p=incidence[i*M+c],q=incidence[i*M+partner[c]];
      assert(skip.lab(p)===i&&skip.lab(q)===i&&orient.lab(p)===c&&orient.lab(q)===partner[c]);
      witness.push([i,c,partner[c],p,q]);}
 }
 let typeB=false;for(let i=0;i<per;i++)if(x(i,1)===m+1){typeB=true;break;}
 let originB=null,runs=null;if(!typeB){let d=m+1,start=(J+t)%2;let v=0;for(let i=0;i<d;i++){let y=x(start+i,2);assert(y===0||y===d);if(y===0)v+=(i%2===0?1:-1);}assert(v%2===0);originB=v/2;runs=0;for(let i=0;i<2*d;i++)if(x(start+i,2)===0&&x(start+i-1,2)!==0)runs++;for(let i=0;i<per;i++)assert((x(i,2)===0)===(x(i+2*d,2)===0));}
 let singletonGap=null;if(A===1){const T=x=>F(x+S);let ar=null;for(let x=-2*S;x<0;x++)if(live(x)&&T(x)>=0){assert(ar===null);ar=x;}
 assert(ar!==null);let y=ar,par=0,steps=0,cnt=[0,0],wit=[null,null];do{let v=T(y);assert(v>y&&live(v));if(v-y>=S+2){cnt[par]++;if(wit[par]===null)wit[par]=[y,v];}y=v;par^=1;steps++;}while(mod(y-ar,per)!==0||par!==0);assert(cnt.every(x=>x>0));singletonGap={ar,steps,winding:(y-ar)/per,longCounts:cnt,witness:wit};}
 const contact={k,J,returnFound:per,firstRepeatedAt:J+t,returnState:q.map(x=>x.toString(16)),transitionBirthMax:transitionMax,transitionBirthViolations:transitionViolations,typeB,originB,runs,singletonGap,fourthLive:A,fifthTransportStrands:K,
   independentOfFifthPhase:true,individuallyImpossible:impossible,
   witness, digest:require("node:crypto").createHash("sha256").update(JSON.stringify(witness)).digest("hex")};
 console.log(JSON.stringify(contact));
}
for(const k of process.argv.slice(2).map(Number))check(k);
