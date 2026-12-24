const z=require("node:zlib");
const data=JSON.parse(z.gunzipSync(Buffer.from(process.argv[2],"base64")));
const C=1000000, stats={graphs:0,nodes:0,cuts:0,pathTerms:0,maxPath:0,forks:0,maxLeafTraceBytes:0};
function cycle(W,p){
 const n=p.length;
 const D=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:W[p[i]][p[j]]-(j<i?C:0)));
 const P=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?[i]:[i,j]));
 const wt=(i,j)=>i===j?0:W[p[i]][p[j]]-(j<i?C:0);
 function accept(q){
  if(q[0]!==q[q.length-1])throw Error("open walk");
  const stk=[q[0]];
  function val(s){let t=0;for(let i=1;i<s.length;i++)t+=wt(s[i-1],s[i]);return t;}
  if(val(q)<=0)throw Error("nonpositive path");
  for(let i=1;i<q.length;i++){
   const x=q[i],j=stk.indexOf(x);
   if(j<0)stk.push(x);
   else {
    const seg=stk.slice(j).concat([x]);
    if(val(seg)>0)return seg.slice(0,-1);
    stk.splice(j+1);
   }
  }
  throw Error("no positive cycle in proof walk");
 }
 for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  let t=D[i][k]+D[k][j];if(t>D[i][j]){
   D[i][j]=t;
   P[i][j]=P[i][k].concat(P[k][j].slice(1));
   if(i===j&&t>0)return accept(P[i][j]);
  }
 }
 return null;
}
function graph(W,todo){
 const bytes=[];
 function visit(p,k){
  stats.nodes++;
  const v=cycle(W,p);
  if(v!==null){stats.cuts++;stats.pathTerms+=v.length;stats.maxPath=Math.max(stats.maxPath,v.length);bytes.push(v.length,...v);return;}
  if(k===todo.length)throw Error("nonrejected complete order "+p.join(','));
  stats.forks++;bytes.push(0);
  const a=todo[k];let prev=null;
  for(let g=1;g<=p.length;g++){
   const t=p.slice(0,g).concat([a],p.slice(g));
   const key=t.join(',');
   if(key===prev)continue;prev=key;
   visit(t,k+1);
  }
 }
 visit([todo[0]],1);
 stats.maxLeafTraceBytes=Math.max(stats.maxLeafTraceBytes,bytes.length);
 // Characters A through O, each byte independently bounded. Does not rely on decoder correctness.
 return bytes.map(b=>String.fromCharCode(b+65)).join("");
}
function walk(x){
 if(x[0]==="s"){walk(x[3]);walk(x[4]);return;}
 if(x[0]!=="h")return;
 stats.graphs++;
 x.push(graph(x[3],x[4]));
}
walk(data.tree);
const encoded=z.gzipSync(JSON.stringify(data),{level:9}).toString("base64");
console.log(JSON.stringify({...stats,encoded:encoded.length}));
for(let j=0;j<encoded.length;j+=12000)console.log("TRACE",encoded.slice(j,j+12000));
