"use strict";
const assert=require("node:assert/strict");
const crypto=require("node:crypto");
const byAnchor = {"1":147,"2":243,"3":6297,"4":9655,"5":9655,"6":8691,"7":34888,"8":580200,"9":580200,"10":76363,"11":196728,"12":196728,"13":385201,"14":868704};
const available = {"15":[3988138,["fbf21ebea208000","40de1415df7fff","d7b1ffffa9841da","16c4e00005633a25","188c4c1800048402","233393e7fffffffd","6a5cae743efce5f8"]],"16":[3988339,["939bbe7ffffffdfa","6c64418000000205","1fffffe0bffed0000","3ffe0012ffff","1ffbc1f5ffffff8b","3e004000008000074","57532af5ab7bfeff4"]],"17":[3988552,["9dfff7fffbfe68ed2","6200080004019712d","65ffffffffff802f","f9a000000000fffd8","1000562253dff07ff7","3fffa9ddacaa000000","36fbafbebf659b25c6"]],"18":[5926235,["70d155e26ec9fffd0a","8f2eaa1db1360402f5","8eb17bfdffffaffff","1f714e8401000010000","3fca7dccc8000000000","35823136fffffffff","7affffff7fe6b03bf2e"]],"19":[5926472,["fbfe7fde259aba72c4c","4018021da65458d3b3","1c9b2e00008000027637","300117fff7ffffd8dda","16f6cf9ffffffffffbed","296d70e0000000000000","48ec2eb83beffffef"]],"20":[2276015,["32ba6fbffffffff88d1","fcd4490000000000772e","1000010040204312ab070","fffffff7fdfbced54f8f","7cf34f497fffffffffba","3830cb0be800800000045","6bd7ffffffff561a8a7bc"]],"21":[4097683,["77beffffffbffedb59fa8","8841000000400124a6057","16d883dbfffffffffd84c9","927fc2400000000027b36","3fff5cea10f3c200f01400","10002315ef0c3dff0febff","b9feffffffbf6838ce11e"]],"22":[4097956,["dbfffffffbcd77cae9d423","2400000004328835162bdc","10000003458f1803abdbbdf","ffffbfc9a50e7fc5424420","1a010400202000101e35f09","25feffffffffffefe0820f6","807d6e54439f7feff"]],"23":[5605184,["d90edbffefffffffee77d24","26b024001000000011880fb","56410000000000815ffc745","1a9ffbfffffffff7ea003a9a","39bfffffffffff32591a964f","6400400000000cda6e569f0","7358fd62a8ee8effdbf7f73e"]],"24":[5605481,["8a0000000f41365a40aeeddb","75fffffff0bec9a5bf511224","40000004cacf272f75dfffff","1bffffffb2530d8d08a200000","37fdff030100000000014aaf0","80200fcfffffffffffeb550e","77a00828f524cfbc000000001"]],"25":[5605790,["3f06d3afffffffffffffe7e81","c0f92c500000000000001817e","117ef6a24000000000008abeec","e81095dbfbd915fffff754113","426ea2b28ee915bb","3ffffffffffffffd4d7116ea04","6cd01bfeb8a042040000000040"]]};
const swap=x=>x===0?2:x===2?0:x;
const lowbit=x=>(x+1n)&~x;
const selected=process.argv.slice(2).map(Number);
const limit=Number(process.env.SLOT_LIMIT||2500000);
assert(Number.isInteger(limit)&&limit>0&&limit<50000000);
function extract() {
  const find=selected.filter(k=>k<15);
  if(!find.length) return;
  const r=8*Math.max(...find)+6;
  const until=Math.max(...find.map(k=>byAnchor[k]));
  const W=r+3;
  const masks=Array.from({length:r},()=>new Uint8Array(W));
  for(let i=1;i<r;i++) if(swap(i)>0)masks[i][swap(i)]=1;
  const block=new Uint8Array(W);
  const secs=Date.now();
  const scan=new Map();
  for(const k of find){const j=byAnchor[k]; if(!scan.has(j))scan.set(j,[]);scan.get(j).push(k);}
  for(let x=1;x<until;x++) {
    block.fill(0);
    if(swap(x)>=x) block[swap(x)-x]=1;
    const origin=x%W;
    for(let i=1;i<r;i++){
      const s=masks[i];
      if(s[origin]) s[origin]=0;
      else {
        let y=0, idx=origin;
        while(block[y]||s[idx]) {y++;if(++idx===W)idx=0;}
        assert(y<=i);
        block[y]=1;if(y)s[idx]=1;
      }
    }
    if(!scan.has(x+1))continue;
    for(const k of scan.get(x+1)) {
      const d=8*k-1, a=[];
      for(let i=d;i<d+7;i++){
        let v=0n;
        const q=masks[i];
        for(let j=0;j<r;j++)if(q[(x+1+j)%W]) v|=1n<<BigInt(j);
        a.push(v.toString(16));
      }
      available[k]=[x+1,a];
      console.log(JSON.stringify({anchor:k,x:x+1,masks:a,sec:(Date.now()-secs)/1000}));
    }
  }
}
function graph(k) {
  const [J,encoded]=available[k],m=4*k,S=m+4;
  const q=encoded.map(x=>BigInt("0x"+x));
  const mask=(1n<<BigInt(m))-1n, cap=1n<<BigInt(S);
  const pop=BigInt(J%2);
  for(let w of q){
    let p=0n;
    while(w){w&=w-1n;p^=1n;}
    assert(p===pop);
  }
  const start=J+2*S;
  let got=0,needed=S*(S-1)/2;
  const labels=Array.from({length:S},(_,j)=>j);
  const first=new Uint32Array(S*S);
  const pairs=[];
  let last=0,end=start+limit, t=J;
  const obs=new Uint8Array(end-J+2*S+1);
  function recordBirths(){
    let b=mask;
    for(let i=0;i<7;i++){
      let a=q[i];
      if(!(a&1n)){const c=lowbit(a|b); assert(c<cap); a|=c;b|=c;}
      q[i]=a>>1n;
    }
    obs[t-J]=Number(b>>BigInt(m));
  }
  for(;t<end;t++){
    recordBirths();
    if(t<start)continue;
    const avail=15^obs[t-J];
    if(!avail)continue;
    assert((avail&(avail-1))===0);
    const d=m+(avail===1?0:avail===2?1:avail===4?2:3);
    const i=t%S,j=(i+d)%S;
    const a=labels[i],b0=labels[j];
    labels[i]=b0;labels[j]=a;
    const h=Math.min(a,b0)*S+Math.max(a,b0);
    if(first[h])continue;
    first[h]=1+t-start;
    pairs.push([t,Math.min(a,b0),Math.max(a,b0)]);
    got++;last=t;
    if(got===needed){end=t+1;t++;break;}
  }
  for(;t<end+2*S;t++)recordBirths();
  // Independent emitter for the same contact graph. Reconstruct the
  // exact residual involution F and follow F(x)-S predecessor links.
  function F(t){
    let delta=0,seen=0;
    for(let d=0;d<4;d++){
      const g=m+d,b=1<<d;
      if(!(obs[t-J]&b)){delta=g;seen++;}
      if(!(obs[t-J-g]&b)){delta=-g;seen++;}
    }
    assert(seen===1,[k,t,seen]);
    return t+delta;
  }
  const lab=new Uint16Array(end+S-(start-2*S+1));
  const floor=start-2*S+1;
  let size=0;
  for(let t=floor;t<start;t++)if(F(t+S)>=start)lab[t-floor]=++size;
  assert(size===S);
  for(let t=start;t<end+S;t++){
    const u=F(t)-S;
    assert(u<t&&u>=floor&&lab[u-floor]);
    lab[t-floor]=lab[u-floor];
  }
  const rename=[];
  for(let slot=0;slot<S;slot++){
    let v=start+S-1;
    v-=(v-slot)%S;
    if(Math.min(v,F(v))>=start)v-=S;
    assert(lab[v-floor]&&rename[lab[v-floor]]===undefined);
    rename[lab[v-floor]]=slot;
  }
  const gotPath=new Int32Array(S*S), pairs2=[];
  for(let t=start;t<end;t++){
    const u=F(t);
    if(u<t)continue;
    const a=rename[lab[t-floor]],b=rename[lab[u-floor]];
    assert(a!==b);
    const h=Math.min(a,b)*S+Math.max(a,b);
    if(gotPath[h])continue;
    gotPath[h]=1;
    pairs2.push([t,Math.min(a,b),Math.max(a,b)]);
  }
  assert.deepEqual(pairs2,pairs);
  const record={k,start,got,needed,last,observed:end-start,missingInWindow:S*(S-1)/2-got,pathReplay:true,
    digest:crypto.createHash("sha256").update(JSON.stringify(pairs)).digest("hex")};
  console.log(JSON.stringify(record));
}
extract();for(const k of selected)graph(k);
