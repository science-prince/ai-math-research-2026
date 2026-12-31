// Bounded exploratory pilot. Run with Node.js.
const chk=(b,s)=>{if(!b)throw Error(s)};
function extract(v){
 const H=(v.length-1)/2,W=(v[0].length-1)/3,P=new Int32Array(W*H).fill(-1),R=[];
 for(let k=0;k<W*H;k++)if(P[k]===-1){
   const q=[k];P[k]=R.length;let xl=W,xr=-1,yl=H,yr=-1;
   for(let j=0;j<q.length;j++){
     const s=q[j],x=s%W,y=(s-x)/W;xl=Math.min(xl,x);xr=Math.max(xr,x);yl=Math.min(yl,y);yr=Math.max(yr,y);
     for(const [dx,dy,wl] of [[-1,0,v[2*y+1][3*x]],[1,0,v[2*y+1][3*x+3]],[0,-1,v[2*y][3*x+1]],[0,1,v[2*y+2][3*x+1]]]){
       const z=s+dx+dy*W;if(wl===" "&&0<=x+dx&&x+dx<W&&0<=y+dy&&y+dy<H&&P[z]===-1){P[z]=R.length;q.push(z)}
     }
   }
   chk((xr-xl+1)*(yr-yl+1)===q.length,"nonrect source shape");
   R.push([xl,yl,xr+1,yr+1]);
 }
 return {W,H,R,P:Array.from(P)};
}
function geom(R){
 const A=R.map(()=>[]);
 for(let i=0;i<R.length;i++)for(let j=i+1;j<R.length;j++){
   const [l,b,r,t]=R[i], [x,y,u,v]=R[j], a=Math.min(r,u)-Math.max(l,x),c=Math.min(t,v)-Math.max(b,y);
   chk(!(a>0&&c>0),"overlapping interiors");
   if(a>=0&&c>=0){A[i].push(j);A[j].push(i)}
 }
 return A;
}
function raster(R,W,H){
 const P=new Int32Array(W*H).fill(-1), A=R.map(()=>new Set());
 for(let i=0;i<R.length;i++){const [l,b,r,t]=R[i];for(let y=b;y<t;y++)for(let x=l;x<r;x++){let k=y*W+x;chk(P[k]===-1,"overlap cells");P[k]=i}}
 for(let y=0;y<H;y++)for(let x=0;x<W;x++){
   const i=P[y*W+x];if(i<0)continue;
   for(const [dx,dy] of [[1,0],[-1,1],[0,1],[1,1]])if(0<=x+dx&&x+dx<W&&y+dy<H){
     const j=P[(y+dy)*W+x+dx];if(j>=0&&i!==j){A[i].add(j);A[j].add(i)}
   }
 }
 return A.map(x=>[...x].sort((a,b)=>a-b));
}
function color(A,k,enabled=null,limit=1e8){
 const n=A.length,C=new Int16Array(n).fill(-1),rem=enabled?enabled.size:n;
 if(enabled)for(let i=0;i<n;i++)if(!enabled.has(i))C[i]=-2;
 const sat=new Int32Array(n),free=new Int32Array(n),cnt=new Int16Array(n*k);
 for(let i=0;i<n;i++)free[i]=A[i].filter(j=>C[j]===-1).length;
 const pop=x=>{let p=0;while(x){x&=x-1;p++}return p};
 let tries=0;
 function dfs(left,used){
   if(++tries>limit)throw Error("color search bound");
   if(!left)return true;
   let z=-1,sz=-1;
   for(let i=0;i<n;i++)if(C[i]===-1){const s=pop(sat[i]);if(z<0||s>sz||(s===sz&&free[i]>free[z])){z=i;sz=s}}
   for(let c=0;c<Math.min(used+1,k);c++)if(!(sat[z]&(1<<c))){
     C[z]=c;for(const j of A[z])if(C[j]===-1){free[j]--;if(cnt[j*k+c]++===0)sat[j]|=1<<c}
     if(dfs(left-1,Math.max(used,c+1)))return true;
     for(const j of A[z])if(C[j]===-1){free[j]++;if(--cnt[j*k+c]===0)sat[j]&=~(1<<c)}
     C[z]=-1;
   }
   return false;
 }
 const ok=dfs(rem,0);if(ok)chk(A.every((xs,i)=>C[i]<0||xs.every(j=>C[j]<0||C[j]!==C[i])),"bad coloring");
 return {ok,tries,colors:ok?Array.from(C):null};
}
function degr(A){const active=new Set(A.keys());let m=0;while(active.size){let i=-1,d=Infinity;for(const x of active){const t=A[x].filter(y=>active.has(y)).length;if(t<d){i=x;d=t}}m=Math.max(m,d);active.delete(i)}return m}

function pluses(R){
 const m=new Map();for(const [i,[x,y,u,v]] of R.entries())for(const k of [x+","+y,x+","+v,u+","+y,u+","+v]){
   if(!m.has(k))m.set(k,[]);m.get(k).push(i);
 }
 return [...m.values()].filter(a=>a.length===4);
}
function independentHit(A,Q){
 const n=A.length,C=Q.map(s=>s.reduce((z,v)=>z|(1<<v),0)),N=A.map((s,i)=>s.reduce((z,v)=>z|(1<<v),1<<i));
 let calls=0;
 function f(S,B){
   calls++;let best=0,t=5;
   for(const m of C)if(!(m&S)){
     const avail=m&~B;if(!avail)return null;
     let d=0,v=avail;while(v){v&=v-1;d++}
     if(d<t){best=avail;t=d;}
   }
   if(!best)return S;
   while(best){const v=best&-best;best^=v;const z=f(S|v,B|N[31-Math.clz32(v)]);if(z!==null)return z;}
   return null;
 }
 return {set:f(0,0),calls};
}
let seed=408200;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)}
function randomTiling(W,H,target){
 const P=Int32Array.from({length:W*H},(_,i)=>i), R=Array.from({length:W*H},(_,i)=>[i%W,Math.floor(i/W),i%W+1,Math.floor(i/W)+1]);
 let k=W*H,fails=0;
 while(k>target&&fails<300){
   let u=rand(P.length),dir=rand(2),v=dir===0?u+(u%W===W-1?-(W-1):1):u+(u+W<P.length?W:-W*(H-1));
   let i=P[u],j=P[v];if(i===j){fails++;continue;}
   const [a,b,c,d]=R[i],[x,y,z,t]=R[j];let box;
   if((b===y&&d===t&&(c===x||z===a))||(a===x&&c===z&&(d===y||t===b)))box=[Math.min(a,x),Math.min(b,y),Math.max(c,z),Math.max(d,t)];
   else {fails++;continue;}
   R[i]=box;R[j]=null;
   for(let yy=y;yy<t;yy++)for(let xx=x;xx<z;xx++)P[yy*W+xx]=i;
   k--;fails=0;
 }
 return R.filter(Boolean);
}
function run(Ws){
 const stats={cases:0,withCross:0,maxCross:0,maxDegreeOfJunctionParticipation:0,failures:0,firstFailure:null,hardestHits:null,maxCalls:0,known:[]};
 for(const R of Ws){const Q=pluses(R),r=independentHit(geom(R),Q);stats.known.push({n:R.length,Q:Q.length,...r});}
 for(let trial=0;trial<12000;trial++){
   const W=5+rand(4),H=5+rand(5),R=randomTiling(W,H,14+rand(14));
   if(R.length>30)continue;
   const Q=pluses(R);stats.cases++;if(!Q.length)continue;stats.withCross++;stats.maxCross=Math.max(stats.maxCross,Q.length);
   const z=independentHit(geom(R),Q);stats.maxDegreeOfJunctionParticipation=Math.max(stats.maxDegreeOfJunctionParticipation,...R.map((_,v)=>Q.filter(q=>q.includes(v)).length));
   if(z.calls>stats.maxCalls){stats.maxCalls=z.calls;stats.hardestHits={R,W,H,plus:Q.length,...z};}
   if(z.set===null){stats.failures++;if(!stats.firstFailure)stats.firstFailure={R,W,H,Q,A:geom(R),...z};}
 }
 return stats;
}

console.log(JSON.stringify(run([require('./Witness13.json').rectangles,require('./Witness.json').rectangles]),null,2));
