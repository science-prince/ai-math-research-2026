// Node.js, exact integer arithmetic, no external dependencies.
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
function certify({R,A,Q},root,omit=-1){
 const n=R.length,F=((1<<n)-1)^(omit<0?0:1<<omit),rm=root.reduce((s,i)=>s|(1<<i),0);
 const masks=A.map(a=>a.reduce((s,i)=>s|(1<<i),0)),qs=Q.map(a=>a.reduce((s,i)=>s|(1<<i),0));
 const extra=F^rm,candidates=root.map(i=>{
   const c=[],allowed=extra&~masks[i];let x=allowed;
   for(;;){const mask=x|(1<<i);let good=true;
     for(let v=0;v<n;v++)if((mask&(1<<v))&&(masks[v]&mask)){good=false;break;}
     if(good&&qs.every(q=>{const a=q&mask;return a>0&&(a&(a-1))===0}))c.push(mask);
     if(x===0)break;x=(x-1)&allowed;
   }
   return c.sort((a,b)=>a-b)
 });
 const pair=(u,v)=>{
   const p=new Map;for(const x of candidates[u])for(const y of candidates[v])if(!(x&y)){
       const z=x|y;if(!p.has(z))p.set(z,[]);p.get(z).push([x,y]);
   }return p;
 };
 const P=pair(0,1),S=pair(2,3),joined=[];
 for(const [x,xs] of P)if(S.has(F^x))for(const a of xs)for(const b of S.get(F^x))joined.push(a.concat(b));
 return {root,options:candidates,pairs:[...P.keys()].sort((a,b)=>a-b),other:[...S.keys()].sort((a,b)=>a-b),numJoined:joined.length,joined};
}

function audit(W){
 const {width,height,rectangles:R,deletions,cliques4:Q}=W,n=R.length,A=geom(R);
 const allEdges=A.flatMap((xs,i)=>xs.filter(j=>i<j).map(j=>[i,j]));
 chk(JSON.stringify(A)===JSON.stringify(raster(R,width,height)),"two geometric readings differ");
 chk(JSON.stringify(W.edgeList)===JSON.stringify(allEdges),"published edge list differs");
 const area=R.reduce((s,[l,b,r,t])=>{chk(0<=l&&l<r&&r<=width&&0<=b&&b<t&&t<=height,"invalid box");return s+(r-l)*(t-b)},0);
 chk(area===width*height,"not fully tiled; disjointness already checked");
 const allQ=[]; for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
   const s=[a,b,c,d];if(s.every((x,i)=>s.slice(i+1).every(y=>A[x].includes(y))))allQ.push(s)
 }
 chk(JSON.stringify(allQ)===JSON.stringify(Q),"clique list differs");
 const valid=(C,k,junk=-1)=>C.length===n&&C.every((c,i)=>i===junk?c===null:Number.isInteger(c)&&0<=c&&c<k)&&allEdges.every(([i,j])=>i===junk||j===junk||C[i]!==C[j]);
 chk(valid(W.fiveColors,5),"invalid explicit 5-coloring");
 chk(deletions.length===n&&deletions.every((x,i)=>x.deleted===i&&valid(x.colors,4,i)),"invalid explicit vertex-deletion certificate");
 const d=color(A,4);chk(!d.ok,"DSATUR returned a 4-coloring");
 const e=certify({R,A,Q},W.coverRoot);
 chk(JSON.stringify(e.options)===JSON.stringify(W.coverOptions),"exact-cover candidate ledger differs");
 chk(JSON.stringify([e.pairs,e.other])===JSON.stringify(W.coverPairUnions)&&e.numJoined===0,"exact-cover obstruction failed");
 let nodes=0,leaves=0;
 const ask=(S,v)=>{let m=15;for(const j of A[v])if(S[j]>=0)m&=~(1<<S[j]);return m};
 function replay(S,T){
   nodes++;for(const [v,c] of T.forced){chk(S[v]===-1&&ask(S,v)===(1<<c),"invalid forced assignment");S[v]=c;}
   if("conflict" in T){chk(S[T.conflict]===-1&&ask(S,T.conflict)===0,"invalid leaf contradiction");leaves++;return}
   const v=T.v,cols=[0,1,2,3].filter(c=>ask(S,v)&(1<<c));
   chk(S[v]===-1&&JSON.stringify(T.arms.map(p=>p[0]))===JSON.stringify(cols),"incomplete branching certificate");
   for(const [c,P] of T.arms){const U=S.slice();U[v]=c;replay(U,P)}
 }
 const U=new Array(n).fill(-1);chk(Q.some(q=>JSON.stringify(q)===JSON.stringify(W.unitProof.root)),"unit certificate root not K4");
 W.unitProof.root.forEach((v,c)=>U[v]=c);replay(U,W.unitProof.tree);
 return {status:"all exact checks passed",width,height,area,rectangles:n,contacts:allEdges.length,fourCliques:Q.length,independentGeometricMethods:2,dsaturFourColorNodes:d.tries,exactCoverOptions:e.options.map(a=>a.length),disjointPairUnions:[e.pairs.length,e.other.length],exactCoverSolutions:e.numJoined,unitProofNodes:nodes,unitProofLeaves:leaves,explicitFiveColoring:true,explicitFourColoringsAfterDeletingOne:deletions.length};
}

console.log(JSON.stringify(audit(require(process.argv[2] || './Witness.json')),null,2));
