// Exact fixture audit, no external dependencies. Run with Node.js.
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

function neq(a,b){return a[0]!==b[0]||a[1]!==b[1]}
function recEdges(R,A){
 const plus=new Map();
 for(const [i,[x,y,u,v]] of R.entries())for(const p of [[x,y],[x,v],[u,y],[u,v]]){
   const k=p.join(",");if(!plus.has(k))plus.set(k,{p,ids:[]});plus.get(k).ids.push(i);
 }
 const edges=[],ind=new Int32Array(R.length),out=new Int32Array(R.length);
 for(const {p:[x,y],ids} of plus.values())if(ids.length===4){
   const a=ids.find(i=>R[i][2]===x&&R[i][3]===y), b=ids.find(i=>R[i][0]===x&&R[i][1]===y);
   chk(a!==undefined&&b!==undefined&&A[a].includes(b),"incorrect opposite-corner diagonal");
   chk(++out[a]===1&&++ind[b]===1,"path indegree/outdegree failed");
   chk(R[a][0]+R[a][1]<R[b][0]+R[b][1],"no strict southwest order");
   edges.push([a,b,ids]);
 }
 return edges;
}
function data(R,C){
 const A=geom(R),rm=recEdges(R,A),tag=new Set(rm.flatMap(([a,b])=>[a+":"+b,b+":"+a]));
 const P=A.map((a,i)=>a.filter(j=>!tag.has(i+":"+j)));
 if(C)chk(P.every((x,i)=>x.every(j=>C[i]!==C[j])),"not a proper planar partial coloring");
 return {A,rm,P};
}
function parity(A,rm,C){
 const ne=new Int32Array(A.length).fill(-1),sw=new Int32Array(A.length).fill(-1),x=[],held=new Map();
 const bad=rm.filter(([u,v])=>C[u]===C[v]);
 for(const [u,v] of bad){ne[u]=v;sw[v]=u;}
 for(let i=0;i<A.length;i++)if(sw[i]===-1&&ne[i]!==-1){
   const path=[];for(let j=i;j!==-1;j=ne[j]){held.set(j,[x.length,path.length%2]);path.push(j)}x.push(path);
 }
 chk([...held.keys()].length===x.reduce((a,v)=>a+v.length,0),"path ownership");
 let clauses=[];
 for(const [v,[i,p]] of held)for(const u of A[v])if(v<u&&held.has(u)){
   const [j,q]=held.get(u);if(i===j)chk(p!==q,"invalid within-path same-parity collision");else clauses.push([i,p,j,q]);
 }
 const formula=new Set(clauses.map(z=>z.join(",")));
 let sols=[];
 chk(x.length<=20,"toy exact parity enumeration out of scope");
 for(let m=0;m<(1<<x.length);m++){
   const at=i=>(m>>i)&1;
   if(clauses.every(([i,p,j,q])=>at(i)!==p||at(j)!==q)){
     const S=[...held].filter(([v,[i,p]])=>at(i)===p).map(([v])=>v), ss=new Set(S);
     chk(S.every(v=>A[v].every(u=>!ss.has(u)))&&bad.every(([u,v])=>ss.has(u)||ss.has(v)),"bad parity witness");
     sols.push(S);
   }
 }
 return {paths:x,clauses:formula.size,solutions:sols,conflicts:bad.map(([u,v])=>[u,v])};
}
function checkGrid(){
 const R=Array.from({length:16},(_,k)=>[k%4,Math.floor(k/4),k%4+1,Math.floor(k/4)+1]);
 const C=R.map(([x,y])=>(x-y+6)%3),good=R.map(([x,y])=>2*(x%2)+(y%2)),{A,rm,P}=data(R,C);
 const D=parity(A,rm,C);chk(D.conflicts.length===9&&D.solutions.length===0,"grid obstruction failed");
 const a=5,b=10,side=v=>rm.filter(([i,j,s])=>v!==i&&v!==j&&s.includes(v));
 chk(side(a).length>0&&side(b).length>0&&D.conflicts.some(e=>e[0]===a&&e[1]===b),"missing direct side-corner obstruction");
 chk(A.every((ls,i)=>ls.every(j=>good[i]!==good[j])),"grid full 4-coloring invalid");
 let strong=0;
 for(let S=0;S<65536;S++)if(A.every((ls,i)=>!(S&(1<<i))||ls.every(j=>!(S&(1<<j))))&&D.conflicts.every(([u,v])=>S&((1<<u)|(1<<v))))strong++;
 chk(strong===0,"independent conflict cover unexpectedly exists");
 return {rectangles:16,removedDiagonals:rm.length,remainingEdges:P.reduce((s,x)=>s+x.length,0)/2,...D,gridIndependentConflictCovers:strong,verifiedAlternativeFullFourColoring:good,sideObstructionVertices:[a,b]};
}
function checkFrame(){
 const q=[[0,0,1,2],[1,0,3,1],[1,1,2,2],[2,1,3,2],[0,2,1,3],[1,2,2,3],[2,2,3,3]],
       N=6,R=[[0,0,8,1],[0,7,8,8],[0,1,1,7],[7,1,8,7]];
 for(let r=0;r<4;r++)for(const [a,b,c,d] of q){
   const X=r&1?[N+1-c,N+1-a]:[a+1,c+1],Y=r&2?[N+1-d,N+1-b]:[b+1,d+1];
   R.push([X[0],Y[0],X[1],Y[1]]);
 }
 const A=geom(R);chk(JSON.stringify(A)===JSON.stringify(raster(R,8,8)),"frame cross geometry failed");
 const area=R.reduce((s,[l,b,r,t])=>s+(r-l)*(t-b),0),deg=A.map(x=>x.length),lo=Math.min(...deg);
 chk(area===64&&lo===6,"frame area/minimum degree unsupported");
 const C=[2,1,0,3,1,0,2,3,3,0,1,0,1,3,2,2,1,0,3,2,0,1,1,2,3,2,3,1,0,0,3,2];
 chk(A.every((ls,i)=>ls.every(j=>C[i]!==C[j])),"frame explicit coloring invalid");
 return {rectangles:R,area,edges:A.reduce((s,x)=>s+x.length,0)/2,degrees:deg,min:lo,proper4color:C};
}
function testKnown(W){
 const R=W.rectangles,{A,rm,P}=data(R,null),c=color(P,4);chk(c.ok,"known planar graph failed 4-color");
 const z=parity(A,rm,c.colors);
 return {n:R.length,deleted:rm.length,planarFour:c.colors,possibleRepairs:z.solutions.length,conflicts:z.conflicts,oneRepair:z.solutions[0]??null};
}
function run(W13,W16){return {grid:checkGrid(),frame:checkFrame(),onePlanarColoringOnEachStageMap:[testKnown(W13),testKnown(W16)]}}

console.log(JSON.stringify(run(require('./Witness13.json'),require('./Witness.json')),null,2));
