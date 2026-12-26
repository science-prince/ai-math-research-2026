const QX=1000,S=1e6,cacheAngle=new Map();
const denY=1000000n*1000000000n, piU=3141592654n;
const fac=Array.from({length:23},(_,i)=>i===0?1n:0n);
for(let i=1;i<fac.length;i++)fac[i]=fac[i-1]*BigInt(i);
const cons=Array.from({length:12},(_,i)=>((i&1)?-1n:1n)*(fac[22]/fac[2*i])*(denY**BigInt(22-2*i)));
function fineAngle(x,y){
 if(Math.abs(x-y)>=2*QX)return 0;
 if(x+y<=2*QX)return S;
 if(x>y)[x,y]=[y,x];
 const key=x*6001+y;
 if(cacheAngle.has(key))return cacheAngle.get(key);
 const minFac=BigInt(x*x+y*y-4*QX*QX)*fac[22]*denY**22n, mul=BigInt(2*x*y);
 let t=Math.max(0,Math.floor(Math.acos((x*x+y*y-4*QX*QX)/(2*x*y))*S/Math.PI)-1);
 t=Math.min(t, S-1);
 if(!Number.isSafeInteger(t)||t<0||BigInt(t)*piU>=3141592653n*BigInt(S)){
   throw Error("invalid finite Taylor argument");
 }
 while(t>0){
    const z=(BigInt(t)*piU)**2n;
    let p=0n;
    for(let j=11;j>=0;j--)p=p*z+cons[j];
    if(mul*p>=minFac)break;
    t--;
 }
 cacheAngle.set(key,t);
 return t;
}



const C=2*S,d=128188,m=15;
const cfg=JSON.parse(process.argv[2]||"[[3150,3250,6],[3000,3150,3],[1850,3000,1]]"),
 limit=+(process.argv[3]||3000000),t0=Date.now();
const ntype=cfg.length, rest=cfg.map(t=>t[2]), TYPES=[5000,5000,m];
const ranges=[...cfg,TYPES],mat=Array.from({length:ntype+1},(_,i)=>Array.from({length:ntype+1},(_,j)=>{
 if(i===ntype&&j===ntype)return d;
 const [a,b]=ranges[i],[c,e]=ranges[j];
 return Math.min(fineAngle(a,c),fineAngle(a,e),fineAngle(b,c),fineAngle(b,e));
}));
function closed(D,P,g,x){
 const n=P.length,sz=n+1;
 const l=new Int32Array(n), r=new Int32Array(n);
 const V=new Int32Array(n),U=new Int32Array(n);
 for(let i=0;i<n;i++){
   const th=mat[P[i]][x];
   l[i]=i<g?th:th-C;r[i]=i<g?th-C:th;
 }
 for(let i=0;i<n;i++){
   let a=-3e6,b=-3e6;
   for(let j=0;j<n;j++){a=Math.max(a,D[i*n+j]+l[j]);b=Math.max(b,r[j]+D[j*n+i]);}
   if(a+b>0)return null;V[i]=a;U[i]=b;
 }
 const X=new Int32Array(sz*sz);
 for(let i=0;i<n;i++){
   const ii=i+(i>=g?1:0);X[ii*sz+g]=V[i];X[g*sz+ii]=U[i];
   for(let j=0;j<n;j++)X[ii*sz+j+(j>=g?1:0)]=Math.max(D[i*n+j],V[i]+U[j]);
 }
 return X;
}

function slow(D,P,g,x){
 const n=P.length,sz=n+1,X=new Int32Array(sz*sz);
 for(let i=0;i<n;i++){
   const ii=i+(i>=g?1:0),th=mat[P[i]][x];
   X[ii*sz+g]=i<g?th:th-C;X[g*sz+ii]=i<g?th-C:th;
   for(let j=0;j<n;j++)X[ii*sz+j+(j>=g?1:0)]=D[i*n+j];
 }
 for(let k=0;k<sz;k++)for(let i=0;i<sz;i++)for(let j=0;j<sz;j++){
   const t=X[i*sz+k]+X[k*sz+j];
   if(t>X[i*sz+j])X[i*sz+j]=t;
   if(X[i*sz+i]>0)return null;
 }
 return X;
}
const update=process.argv[4]==="floyd"?slow:closed;

const D=new Int32Array(m*m),P=Array(m).fill(ntype);
for(let i=0;i<m;i++)for(let j=0;j<m;j++)D[i*m+j]=((j-i+m)%m)*d-(j<i?C:0);
const anchor=rest.findIndex(a=>a>0),state=Array(m).fill(-1);
let nodes=0,attempts=0,failed=0,cap=false,witness=null;
function visit(D,P,x,from){
 if(++nodes>limit){cap=true;return;}
 while(x<ntype&&!rest[x]){x++;from=1;}
 if(x===ntype){witness=state.slice();return;}
 const pre=[];let outer=-1;
 for(let g=0;g<P.length;g++)if(P[g]===ntype&&outer>=0)pre[outer++]=g;else if(P[g]===ntype)outer=0;
 pre[m-1]=P.length;
 for(let q=from;q<m;q++){
   if(state[q]>=0)continue;
   let avail=0;for(let i=q;i<m;i++)if(state[i]<0)avail++;
   if(avail<rest[x])break;
   attempts++;
   const g=pre[q],X=update(D,P,g,x);
   if(X===null){failed++;continue;}
   const Q=P.slice();Q.splice(g,0,x);
   state[q]=x;rest[x]--;
   visit(X,Q,x,q+1);
   rest[x]++;state[q]=-1;
   if(witness||cap)return;
 }
}
if(anchor>=0){
 const X=update(D,P,1,anchor);
 if(X){P.splice(1,0,anchor);rest[anchor]--;state[0]=anchor;visit(X,P,anchor,1);}
}else witness=[];
console.log(JSON.stringify({cfg,mat,nodes,attempts,failed,cap,witness,complete:!cap&&!witness,algorithm:process.argv[4]||'incremental',ms:Date.now()-t0}));
if(cap||witness)process.exitCode=2;

