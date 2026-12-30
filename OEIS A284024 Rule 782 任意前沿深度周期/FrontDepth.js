// Scalar unary-map monodromy in the moving-depth coordinates.
const D=+process.argv[1], cap=+process.argv[2], crypto=require('crypto');
const sha=x=>crypto.createHash('sha256').update(x).digest('hex'), rows=[],meta=[];
const get=(d,t)=>{
 if(d<0)return [];
 if(t<d)throw Error('early');
 const {a,T,P}=rows[d];
 return a[(t>=T?T+(t-T)%P:t)-d];
};
const bit=(d,t,y)=>d>=Math.abs(y)?get(d,t)[Math.abs(y)]:0;
const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
function map(d,t,y){
 let c=bit(d-1,t,y);
 let r=bit(d-2,t,y)+bit(d-1,t,y+1)+bit(d-1,t,y-1);
 return [r===0?c:Number(r===1||r===4),Number(r+1===1||r+1===4)];
}
function advance(d,t,g){return g.map((v,y)=>map(d,t,y)[v]);}
function hex(a){let b=0n;for(let i=a.length-1;i>=0;i--)b=(b<<1n)|BigInt(a[i]);return b.toString(16);}
const s=Date.now();
for(let d=0;d<=D;d++){
 const T0=Math.max(d,...[d-1,d-2].filter(z=>z>=0).map(z=>rows[z].T));
 const P0=Math.max(1,...[d-1,d-2].filter(z=>z>=0).map(z=>rows[z].P));
 if(T0-d+3*P0>cap)throw Error('cap');
 let a=[Array.from({length:d+1},(_,y)=>y===0?1:bit(d-y,d,0))];
 for(let t=d;t<T0;t++)a.push(advance(d,t,a[a.length-1]));
 // Compute each period map on BOTH potential inputs, independent of actual state.
 let maps=Array.from({length:d+1},()=>[0,1]);
 for(let t=T0;t<T0+P0;t++)maps=maps.map(([a,b],y)=>{const f=map(d,t,y);return [f[a],f[b]];});
 const eventualP=maps.some(([a,b])=>a===1&&b===0)?2*P0:P0;
 let T=T0+P0,P=eventualP;
 for(let t=T0;t<T+P;t++)a.push(advance(d,t,a[a.length-1]));
 if(!eq(a[T-d],a[T+P-d]))throw Error('monodromy return');
 while(P>1 && Array.from({length:P/2},(_,j)=>eq(a[T+j-d],a[T+j+P/2-d])).every(Boolean))P/=2;
 while(T>d&&eq(a[T-1-d],a[T-1+P-d]))T--;
 rows.push({a:a.slice(0,T+P-d),T,P});
 for(let t=d;t<T+P;t++){
  if(!eq(advance(d,t,get(d,t)),get(d,t+1)))throw Error('bad recurrence');
  if(bit(d,t,d)!==Number((t&d)===d))throw Error('Pascal');
 }
 if(P<2**(d?Math.floor(Math.log2(d))+1:0))throw Error('Pascal period');
 const rec=[d,T,P,sha(Array.from({length:T+P-d},(_,j)=>hex(get(d,d+j))).join(','))];
 meta.push(rec);console.log('DEPTH',JSON.stringify(rec));
}
console.log('SUMMARY',meta.length,Math.max(...meta.map(x=>x[1])),Math.max(...meta.map(x=>x[2])),'sha',sha(JSON.stringify(meta)),'elapsedMs',Date.now()-s);