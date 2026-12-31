"use strict";
function packingStats(lean) {
  const end=lean.indexOf("def phaseIds");
  const entries=[...lean.slice(0,end).matchAll(/⟨(\d+),0x([0-9a-f]+),(\d+),(\d+)⟩/g)];
  if(entries.length!==626) throw Error("unexpected count of seed keys");
  let bitsTotal=0,dense=0,sparse=0,seg=0,flex=0,chosen=[0,0,0];
  for(const [,ell,hex] of entries) {
    const seed=BigInt("0x"+hex),positions=[];
    for(let j=0;j<hex.length*4;j++) if((seed>>BigInt(j))&1n) positions.push(j);
    const chunks=[];
    for(let k=0;k*16<hex.length*4;k++) {
      const v=Number((seed>>BigInt(16*k))&65535n);
      if(v) chunks.push([16*k,v]);
    }
    if(positions.reduce((s,p)=>s|(1n<<BigInt(p)),0n)!==seed ||
       chunks.reduce((s,[i,v])=>s|(BigInt(v)<<BigInt(i)),0n)!==seed ||
       positions.some(i=>i>=Number(ell))) throw Error("decoded seed mismatch");
    const sourceForm=[
      "0x"+hex,
      "bitsOf id ["+positions.join(",")+"]",
      "unpack ["+chunks.map(([p,v])=>"("+p+",0x"+v.toString(16)+")").join(",")+"]"
    ];
    const sz=sourceForm.map(v=>v.length),m=Math.min(...sz);
    bitsTotal+=positions.length;
    dense+=sz[0];sparse+=sz[1];seg+=sz[2];flex+=m;chosen[sz.indexOf(m)]++;
  }
  return {keys:entries.length,setBits:bitsTotal,denseSeedChars:dense,allSparseSeedChars:sparse,
    allChunkSeedChars:seg,perSeedShortestChars:flex,reduction:(dense-flex)/dense,choicesDenseSparseChunks:chosen};
}

const fs=require("node:fs");
console.log(JSON.stringify(packingStats(JSON.parse(fs.readFileSync(0,"utf8")).lean)));
