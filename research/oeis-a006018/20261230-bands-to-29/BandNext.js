"use strict";
const assert=require("node:assert/strict");
const h=require("node:crypto");
const oldAnchor=[892502,["df4909bc490004000000046","20b6f643b6bedbeffffffb9","ac00000000412090affe34b","153fffffffb7dff7f5001cb4","2aaa8000004820006a93d999","15557ffffffecfdc946c2666","a34f0a9881134230188567d","75cb0f5677e5fbffff77a982","c6736a51582a800000019512","398c95aea7de7d7edfbe6aed","6272241a0001028124400026","19d8ddbe5ffffffffdbffffd9","3fffdc721dffeff80a8000000","2000238de2001007f77ffffff","5ffffca040c332cc9fe400000","35fbf3ccd336013c1377","ef041e354000000000083ec8a","10fbe1cabfffffffffffffffd","890000000000022afbb1d0212","24fffffffffffdd5064f3ffef","37e915bbffffffffffdfea4cb8","3d37fa4400000000000004b145","4426e78ba40820000000000065","13d81f775bf7ffffffffffff9a","c85ee8fcffffdffffffffac59d"]];
const previous={"23":[[5604899,5605183],98238,["d90edbffefffffffee77d24","26b024001000000011880fb","56410000000000815ffc745","1a9ffbfffffffff7ea003a9a","39bfffffffffff32591a964f","6400400000000cda6e569f0","7358fd62a8ee8effdbf7f73e","ca7029d5711710024080881","ffffffe17d934b7ea2244914","1e826cb4815ddbb6eb","1fffffecd4c36342288000008","133b3c9cbdd77fffff7","1007e7effffffffff5aa87e","3feff81800000000000a55785","85ff7d70adb3043ffffffffb","77a00828f524cfbc000000000","c1b4ebfffffffffffff9fa070","3e4b140000000000000605f8f","117ef6a24000000000008abeec","e81095dbff7b22bffff754113","400000000084dd40aca3ba456","3bfffffffffffffffd35c45ba9","7ffd9a037fd714084040000000","265fc8028ebf7b7bfffffff","285d52b2072fffffffffffffff"]],"24":[[5605184,5605480],0,["8a0000000f41365a40aeeddb","75fffffff0bec9a5bf511224","40000004cacf272f75dfffff","1bffffffb2530d8d08a200000","37fdff030100000000014aaf0","80200fcfffffffffffeb550e","77a00828f524cfbc000000001","85ff7d70adb3043fffffffff","f258a0000000000000302fc7e","da75fffffffffffffcfd0381","42576fffffffffffdd5044e2","1fbda890084dd4000022afbb1d","3ffffffff7b22bea6b88b75220","15947748adff","132fe401475fbdfbffffffffdf","6cd01bfeb8a042040000000000","56a6fc6800000000000000142e"]],"25":[[5605481,5605789],0,["3f06d3afffffffffffffe7e81","c0f92c500000000000001817e","117ef6a24000000000008abeec","e81095dbfbd915fffff754113","426ea2b28ee915bb","3ffffffffffffffd4d7116ea04","6cd01bfeb8a042040000000040","132fe401475fbdfbffffffffff","4ac81cbfffffffffffffff5e8a"]]};
const J=oldAnchor[0], startRow=183, groups=6, R=startRow+groups*8, W=R+3;
function boundary(x){return x===0?2:x===2?0:x;}
function trueStart(method){
 const a=Array.from({length:R},()=>new Uint8Array(W));
 const occupied=Array.from({length:R},(_,i)=>1n<<BigInt(boundary(i)));
 const block=new Uint8Array(W);
 for(let i=1;i<R;i++){const d=boundary(i);if(d>0)a[i][d]=1;}
 const start=Date.now();
 for(let x=1;x<J;x++){
   if(method==="ring"){
     const off=x%W,v=boundary(x)-x;block.fill(0);if(v>=0)block[v]=1;
     for(let i=1;i<R;i++){
        const row=a[i];
        if(row[off]){row[off]=0;continue;}
        let d=0,j=off;
        while(block[d]||row[j]){d++;if(++j===W)j=0;}
        assert(d<=i);block[d]=1;if(d)row[j]=1;
     }
   }else{
     const base=Math.max(0,x-R);
     let v=1n<<BigInt(boundary(x)-base);
     for(let i=1;i<R;i++){
        const z=occupied[i]|v;
        const b=(z+1n)&~z;
        occupied[i]|=b;v|=b;
     }
     if(x>=R){for(let i=1;i<R;i++)occupied[i]>>=1n;}
   }
 }
 let output=[];
 if(method==="ring"){
   for(let i=startRow;i<R;i++){
     let s=0n;
     for(let u=0;u<R;u++)if(a[i][(J+u)%W])s|=1n<<BigInt(u);
     output.push(s);
   }
 }else{
   const shift=BigInt(J-Math.max(0,J-R));
   output=occupied.slice(startRow).map(x=>x>>shift);
 }
 const bins=output.map(x=>x.toString(16));
 assert.deepEqual(bins.slice(0,25),oldAnchor[1]);
 console.log(JSON.stringify({method,J,R,masks:bins,elapsed:(Date.now()-start)/1000,
   anchorDigest:h.createHash("sha256").update(JSON.stringify(bins)).digest("hex")}));
 return output;
}
function cross(state,k,J,maxspan){
 const m=4*k, base=(1n<<BigInt(m))-1n, cap=1n<<BigInt(m+4);
 let run=0,wrong=0,peak=0,marks=0,first7=0;
 const start=Date.now();
 for(let j=J;j<J+maxspan;j++){
   let b=base,c=true,c7=true;
   for(let i=0;i<state.length;i++){
     let row=state[i];
     if(!(row&1n)){
       let add;
       if(method==="ring"){const t=row|b;add=(t+1n)&~t;}
       else {
         let used=(row|b)>>BigInt(m), first=m;
         while(used&1n){first++;used>>=1n;}
         add=1n<<BigInt(first);
       }
       assert(add<=1n<<BigInt(8*k-1+i));
       if(i<8&&add>=cap)c=false;
       if(i<7&&add>=cap)c7=false;
       b|=add;row|=add;
     }
     state[i]=row>>1n;
   }
   if(!c7)first7++;
   if(!c){run=0;wrong++;}
   else {run++;peak=Math.max(peak,run);}
   if(run!==12*(k+1)-3)continue;
   const ans={k:k+1,old:k,J,strip:[j-run+1,j],violations:wrong,sevenViolations:first7,elapsed:(Date.now()-start)/1000,
        newSeed:state.slice(8).map(x=>x.toString(16))};
   if(previous[k]){
     assert.deepEqual(ans.strip,previous[k][0]);assert.equal(wrong,previous[k][1]);
     assert.deepEqual(state.slice(0,previous[k][2].length).map(w=>w.toString(16)),previous[k][2]);
   }
   console.log(JSON.stringify(ans));
   return j+1;
 }
 console.log(JSON.stringify({k:k+1,noneThrough:J+maxspan-1,wrong,first7,peak}));
 return null;
}
const method=process.argv[2]||"ring";
let state=trueStart(method), cut=J;
for(let k=23;k<23+groups;k++){
 const end=cross(state,k,cut,Number(process.env.STEP_LIMIT||16000000));
 if(!end)break;
 cut=end;state=state.slice(8);
}
