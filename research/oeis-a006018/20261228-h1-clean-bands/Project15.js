"use strict";
const assert=require("node:assert/strict");
function findStrip(st,k,start,steps){
 let m=4*k,lo=(1n<<BigInt(m))-1n,hi=1n<<BigInt(m+3), need=12*(k+1)-3;
 let run=0,maxRun=0,bad=0,t0=Date.now();
 for(let j=start;j<start+steps;j++){
  let take=lo,wrong=false;
  for(let i=0;i<st.length;i++){
   let w=st[i];
   if(!(w&1n)){
    const v=w|take,b=(v+1n)&~v;
    w|=b;take|=b;if(i<8&&b>hi)wrong=true;
   }
   st[i]=w>>1n;
  }
  if(wrong){run=0;bad++;}
  else if(++run>maxRun) {
   maxRun=run;
   if(run===need) return {k,m,start,steps,found:[j-need+1,j],bad,maxRun,tail:st.map(w=>w.toString(16)),sec:(Date.now()-t0)/1000};
  }
 }
 return {k,m,start,steps,found:null,bad,maxRun,tail:st.map(w=>w.toString(16)),sec:(Date.now()-t0)/1000};
}
let seed=[868704,["882000010378505","77dffffefc87afa","1ffffa9841da9427","2440de7be256bd8","3dbbf77ff5931306","20000a6cecf9","3effd9537146da50","410906ac8eb925af","7ff6ffffffeea025","8000000000115fda","17ffda0000000001","1e80025ff01fffffe","80000000fe0e80ff","37fffffbffff17f00","10ffe40d5f3edf","7ffef405bfbb0c120","fffffbffdb4a87950","2424786af","ffa0065","1ffffffff82005bf9a","2776b08007d0004005","18894f7ff4fffffffa","5c4d0f7bef7fff","7fffa3b2fb84108000","89b00017ab868aaf13"]], j=seed[0],st=seed[1].map(x=>BigInt("0x"+x));
for(let k=15;k<=17;k++){
 const r=findStrip(st,k,j,20000000);
 console.log(JSON.stringify(r));
 if(!r.found)break;
 if(k===15) assert.deepEqual(r.found,[3987949,3988137]);
 j=r.found[1]+1;st=st.slice(8);
}