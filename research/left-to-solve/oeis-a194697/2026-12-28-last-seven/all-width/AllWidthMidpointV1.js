/* Independent full-set transcript from prior exact midpoint engine.
   Run: node AllWidthMidpointV1.js ObliqueCompareV1.js
   Source is the already verified independent engine in #443, modulated only
   by its existing report callback. No changes to its simulation. */
const fs=require("fs"), crypto=require("crypto");
if (process.argv.length!==3) throw Error('supply ObliqueCompareV1.js');
const src=fs.readFileSync(process.argv[2],"utf8");
if (crypto.createHash("sha256").update(src).digest("hex")!== "7d14c6400b0ab69c8f64e35c303a22280210874c7907610d21403e53b3098be3") throw Error('wrong prior source');
eval(src.slice(0,src.indexOf('const result =')) + `
const lex=(a,b)=>a[0]-b[0] || a[1]-b[1];
const cmp=(a,b)=>lex(a[0],b[0]) || lex(a[1],b[1]);
const und=(a,b)=>lex(a,b)<=0?[a,b]:[b,a];
const enc=JSON.stringify;
const fullHash=crypto.createHash('sha256');
for(let h=1;h<=160;h++){
 const cur=crypto.createHash('sha256'), initial=[];
 const lip=i=>[i,h+Math.floor((i+1)/2)];
 const uniq=xs=>[...new Map(xs.map(e=>[enc(e),e])).values()].sort(cmp);
 for(let i=0;i<2*h;i++){
  const p=lip(i),q=lip(i+1);initial.push(und(p,q),und([p[1],p[0]],[q[1],q[0]]));
 }
 for(let i=0;i<h;i++){
  const p=[i,h-1-i];initial.push(und(p,[i+1,h-1-i]),und(p,[i,h-i]));
 }
 cur.update(enc([h,0,uniq(initial)])+'\\n');
 let prev=[];
 room(h,({j,alive,heads,near})=>{
  if(j>1){
   const live=heads.map(p=>{const N=near.get(p.join(','));if(N.length!==1) throw Error('not singleton');return [p,N[0]];}).sort(cmp);
   cur.update(enc([h,j-1,prev,live])+'\\n');
   if(j===2*h+1&&live.length!==0) throw Error('nonempty terminal '+h);
  }
  prev=uniq(alive.map(([p,q])=>und(p,q)));
 });
 fullHash.update(cur.digest('hex')+'\\n');
}
console.log(JSON.stringify({checked:[1,160],fullSetDigest:fullHash.digest('hex')}));
`);
