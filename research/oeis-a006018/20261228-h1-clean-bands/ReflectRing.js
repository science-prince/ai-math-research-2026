"use strict";
const assert=require("node:assert/strict");
const crypto=require("node:crypto");

const boundary=x=>x===0?2:x===2?0:x;
function scan(K,N, focus=16) {
  let R=K*8+1, W=R+3;
  let pending=Array.from({length:R},()=>new Uint32Array(W));
  for (let i=1;i<R;i++) if(boundary(i)>0) pending[i][boundary(i)]=1;
  let block=new Uint8Array(R), maxRun=Array(K+1).fill(0), run=Array(K+1).fill(0);
  let found=Array(K+1).fill(null), seeds={}, longCounts=Array(K+1).fill(0);
  let buf=Buffer.allocUnsafe(R*2*256), pos=0, dig=crypto.createHash("sha256");
  let j=1, start=Date.now();
  for (;j<=N;j++) {
    let jp=j%W, u=boundary(j)-j, high=u, born=null;
    block.fill(0);
    if(u>=0) block[u]=1;
    buf.writeUInt16LE(u+R,pos); pos+=2;
    for(let i=1,k=1,goal=8*k-2;i<R;i++) {
      const f=pending[i], v=f[jp];
      if(v) { u=v-1-j; f[jp]=0; }
      else {
        u=0;
        while(block[u]||f[(jp+u)%W]) u++;
        assert(u<=i,[i,j,u]);
        if(u) f[(jp+u)%W]=j+1;
        block[u]=1;
      }
      high=Math.max(high,u);
      buf.writeUInt16LE(u+R,pos); pos+=2;
      if(i===goal) {
        const H=4*k-1, need=12*k-3;
        if(j>=H) {
          if(high>H) { run[k]=0; longCounts[k]++; }
          else if(++run[k] > maxRun[k]) {
            maxRun[k]=run[k];
            if(run[k]===need) {
              found[k]=[j-need+1,j];
              console.log(JSON.stringify({strip:k,from:j-need+1,to:j}));
              (born??=[]).push(k);
            }
          }
        }
        k++; goal+=8;
      }
    }
    if(born) for(const k of born) {
      const d=8*k-1;
      seeds[k]=[j+1,pending.slice(d,d+25).map(w=>[...Array(R)].reduce((s,_,r)=>w[(jp+1+r)%W]?s|(1n<<BigInt(r)):s,0n).toString(16))];
    }
    if(pos===buf.length) { dig.update(buf);pos=0; }
  }
  dig.update(buf.subarray(0,pos));
  console.log(JSON.stringify({R,N,digest:dig.digest("hex"),found,maxRun,longCounts,sec:(Date.now()-start)/1000}));
  console.log(JSON.stringify({seeds}));
}
scan(Number(process.argv[2]||18),Number(process.argv[3]||200000),Number(process.argv[4]||16));