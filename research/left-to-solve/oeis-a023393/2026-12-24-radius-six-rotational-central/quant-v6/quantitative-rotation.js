const fs=require('fs');
const order=+process.argv[14]||2;
if(![2,3,7].includes(order))throw Error("unneeded order");
const hasOrigin=28%order===1;
const N=(28-(hasOrigin?1:0))/order,B=20,U=100,S=1e6,TURN=Math.ceil(2*S/order),LEN=U+1;
const crypto=require("node:crypto");
const raw=fs.readFileSync(process.argv[12]||"T.txt");
if(crypto.createHash("sha256").update(raw).digest("hex")!=="af84c6ba29ee7f429630c2d1fc55f0c512e908552138455e85a03b403d4b4808")throw Error("changed low-angle table");
const T=Int32Array.from(raw.toString("utf8").match(/\d+/g),Number);
const plain=process.argv[13]==="plain";
const direct=process.argv[13]==="direct";
const alternate=process.argv[13]==="alternate";


const QX=1000, V=+process.argv[15]||5005, J=Math.floor((V*V-4*QX*QX+V-1)/V), cacheAngle = new Map();
const denY=1000000n*1000000000n, piU=3141592654n;
const fac=Array.from({length:23},(_,i)=>i===0?1n:0n);
for(let i=1;i<fac.length;i++)fac[i]=fac[i-1]*BigInt(i);
const cons=Array.from({length:12},(_,i)=>((i&1)?-1n:1n)*(fac[22]/fac[2*i])*(denY**BigInt(22-2*i)));
function fineAngle(x,y){
 if(Math.abs(x-y)>=2*QX)return 0;
 if(x+y<=2*QX)return S;
 if(x>y)[x,y]=[y,x];
 const key=x*(V+1)+y;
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

if(!((J-1)*V<V*V-4*QX*QX&&V*V-4*QX*QX<=J*V&&J*J<V*V-4*QX*QX))throw Error('invalid saturation endpoints');
const d=fineAngle(V,V);
if(16*d<=2*S||Math.floor(15/order)*d>TURN)throw Error('capacity count not certified');
const k=+process.argv[2], m=N-k, budget=+(process.argv[3]||1000000), opt=+(process.argv[4]||0);
const circ=TURN;
function rfLow(L,i){return i>=k?V:L[i];}
function rfHigh(H,i){return i>=k?V:H[i];}
function finePair(L,H,i,j){
 const y=rfHigh(H,j);
 if(i===j)return fineAngle(y,y);
 return Math.min(fineAngle(rfLow(L,i),y),fineAngle(Math.min(rfHigh(H,i),y),y));
}

const graphBudget=+(process.env.GRAPH_BUDGET||1000000);
const one=(D,P,g,x)=> {
 const n=P.length, left=new Int32Array(n),right=new Int32Array(n), np=n+1;
 for(let i=0;i<n;i++){
   const theta=W[P[i]*N+x];
   left[i]=i<g?theta:theta-circ;right[i]=i<g?theta-circ:theta;
 }
 const V=new Int32Array(n), U=new Int32Array(n);
 for(let i=0;i<n;i++){
  const di=i*n;
  let a=-3000000,b=-3000000;
  for(let j=0;j<n;j++){
    a=Math.max(a,D[di+j]+left[j]); b=Math.max(b,right[j]+D[j*n+i]);
  }
  if(a+b>0)return null;
  V[i]=a;U[i]=b;
 }
 const X=new Int32Array(np*np);
 // Keep point labels in old order or index remapped by insertion
 for(let i=0;i<n;i++){
    const jx=i<g?i:i+1, di=i*n, ji=jx*np;
    X[ji+g]=V[i]; X[g*np+jx]=U[i];
    for(let j=0;j<n;j++)X[ji+(j<g?j:j+1)]=Math.max(D[di+j],V[i]+U[j]);
 }
 return X;
};

function slowInsertion(D,P,g,x){
 const n=P.length,np=n+1, X=new Int32Array(np*np);
 for(let i=0;i<n;i++){
   const ii=i+(i>=g?1:0), theta=W[P[i]*N+x];
   X[ii*np+g]=i<g?theta:theta-circ;
   X[g*np+ii]=i<g?theta-circ:theta;
   for(let j=0;j<n;j++)X[ii*np+j+(j>=g?1:0)]=D[i*n+j];
 }
 for(let t=0;t<np;t++)for(let i=0;i<np;i++)for(let j=0;j<np;j++){
   const z=X[i*np+t]+X[t*np+j];
   if(z>X[i*np+j])X[i*np+j]=z;
   if(X[i*np+i]>0)return null;
 }
 return X;
}
const insert=direct?slowInsertion:one;

let W=null, stateNodes=0;


function phWindow(X,P,x,g,row){
 const n=P.length;
 let lo=-circ, hi=circ;
 for(let i=0;i<n;i++){
    const theta=W[P[i]*N+x], adj=i<g?0:circ;
    lo=Math.max(lo,X[row*n+i]+theta-adj);
    hi=Math.min(hi,-X[i*n+row]-theta+circ-adj);
 }
 return [lo,hi];
}
const compatAsc=(a,b,th)=> b[2]-a[1]>=th&&b[1]-a[2]<=circ-th&&b[4]-a[3]>=th&&b[3]-a[4]<=circ-th;
function isCompat(a,b,th,ord){
  if(ord>0) return a[0]<=b[0] && compatAsc(a,b,th);
  if(ord<0) return a[0]>=b[0] && compatAsc(b,a,th);
  return (a[0]<=b[0] && compatAsc(a,b,th))||(a[0]>=b[0]&&compatAsc(b,a,th));
}
function acDomains(X,P,R,dup,type,anchor){
 const s=R.length,n=P.length;
 const A=[];
 const ar=P.indexOf(anchor);
 let memo=new Map();
 for(let t=0;t<s;t++){
   const lab=R[t], id=type(lab);
   if(memo.has(id)){A.push(memo.get(id));continue;}
   let lower=dup[id]===undefined?1:P.indexOf(dup[id])+1;
   const d=findpos(X,P,lab,lower,n);
   if(!d.length)return null;
   const C=d.map(g=>[g,...phWindow(X,P,lab,g,0),...phWindow(X,P,lab,g,ar)]);
   A.push(C);memo.set(id,C);
 }
 let changed=true,loop=0;
 while(changed&&loop++<6){
   changed=false;
   for(let i=0;i<s;i++)for(let j=0;j<s;j++)if(i!==j){
     const ord=type(R[i])===type(R[j])?(i<j?1:-1):0;
     const th=W[R[i]*N+R[j]];
     let Ci=A[i],Cj=A[j],newI=null;
     // only instantiate a narrowed array on the first unsupported candidate
     for(let u=0;u<Ci.length;u++){
        let ok=false;
        for(let v=0;v<Cj.length;v++)if(isCompat(Ci[u],Cj[v],th,ord)){ok=true;break;}
        if(!ok){if(newI===null)newI=Ci.slice(0,u);}
        else if(newI!==null)newI.push(Ci[u]);
     }
     if(newI!==null){if(!newI.length)return null;changed=true;A[i]=newI;}
   }
 }
 let b=-1,gaps=[];
 for(let i=0;i<s;i++){
   const id=type(R[i]);if(R.slice(0,i).some(p=>type(p)===id))continue;
   if(b<0||A[i].length<gaps.length){b=i;gaps=A[i].map(x=>x[0]);}
 }
 return {b,gaps};
}


function findpos(X,P,ix,lower,upper){
  const n=P.length, dif=new Int32Array(n+2), tie=new Int32Array(n);
  for(let i=0;i<n;i++)tie[i]=W[P[i]*N+ix];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const b=tie[i]+tie[j];
    if(X[j*n+i]+b>0){dif[i+1]++;dif[j+1]--;}
    if(X[i*n+j]+b>circ){
      lower=Math.max(lower,i+1);upper=Math.min(upper,j);
      if(lower>upper)return [];
    }
  }
  let score=0,C=[];
  for(let g=1;g<=upper;g++){score+=dif[g];if(g>=lower&&score===0)C.push(g);}
  return C;
}

function certifyOrder(L,H,mode=3) {
 W=new Int32Array(N*N);
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
   const w=finePair(L,H,i,j);
   W[i*N+j]=W[j*N+i]=w;
 }
 const seeds=Array.from({length:m},(_,i)=>k+i);
 let D=new Int32Array(m*m);
 for(let i=0;i<m;i++) for(let j=0;j<m;j++){
  D[i*m+j]=((j-i+m)%m)*d-(j<i?circ:0);
 }
 // D is exact closure for m equal outer points with all directed gaps >= d.
 const anchor=k-1;

 if(m>0){
   D=insert(D,seeds,1,anchor); 
   if(D===null)return {answer:false,witness:null,stateNodes:0};
   seeds.splice(1,0,anchor);
 }else{
   D=new Int32Array(1);
   seeds.push(anchor);
 }
 stateNodes=0;
 const remain=Array.from({length:k-1},(_,i)=>k-2-i);

 const ty=Int32Array.from({length:k},(_,i)=>i);
 for(let i=0;i<k-1;i++)for(let j=0;j<i;j++){
  if(L[i]!==L[j]||H[i]!==H[j])continue;
  let eq=true;
  for(let u=0;u<N;u++)if(u!==i&&u!==j&&W[i*N+u]!==W[j*N+u]){eq=false;break;}
  if(eq){ty[i]=ty[j];break;}
 }
 const type=n=>ty[n];

 const used={};
 let witness=null,nvisit=0;
 function inner(X,P,R,dup){
   if(++stateNodes>graphBudget)return true;
   if(R.length===0){witness=[P,X.slice(0,P.length)];return true;}
   let bi=-1, BG=null,n=P.length;
   if(mode&2){
      const a=acDomains(X,P,R,dup,type,anchor);
      if(!a)return false;
      bi=a.b;BG=a.gaps;
   } else {
   let examined=new Set();
   for(let ii=0;ii<R.length;ii++){
     const ix=R[ii], typ=type(ix);
     if(examined.has(typ)) continue;
     examined.add(typ);
     let C=[];
     let lower=dup[typ]===undefined?1:P.indexOf(dup[typ])+1;
     let upper=(!mode||type(anchor)!==typ)?n:P.indexOf(anchor); 
     // Other points of identical anchor type can all be before the anchor by relabeling; 
     // choosing anchor as last of identical type is only valid if all lie in its same gap or
     // selected after choice of cyclic anchor. Avoid that bound.
     upper=n;
     C=direct? Array.from({length:Math.max(0,upper-lower+1)},(_,j)=>lower+j).filter(g=>insert(X,P,g,ix)!==null)
             : findpos(X,P,ix,lower,upper);
     if(C.length===0)return false;
     if(!BG||C.length<BG.length){ bi=ii;BG=C;if(C.length===1)break; }
   }
   }
   const lab=R[bi],nr=R.filter((_,i)=>i!==bi), nd={...dup,[type(lab)]:lab};
   for(const g of BG){
    const Y=insert(X,P,g,lab); if(Y===null)throw Error('wrong findpos');
    const Q=P.slice();Q.splice(g,0,lab);
    if(inner(Y,Q,nr,nd))return true;
   }
   return false;
 }
 const answer=inner(D,seeds,remain,used);
 return {answer,witness,stateNodes};
}

const refThreshold=+(process.argv[5]||100), maxAng=+(process.argv[6]||5000000);
const noprune=+(process.argv[7]||0);
const low0=+(process.argv[8]||QX),high0=+(process.argv[9]||J);
const stride=+(process.argv[10]||50),runtimeCap=+(process.argv[11]||600000);
let nodes=0,ng=0,ngNodes=0,ls=0,cap=0,residual=null,complete=true, count=new Uint32Array(12);
let begin=Date.now(),stamp=0,terminal=false;
const acMode=plain||direct||alternate?1:3;
const M=new Int32Array(N*N), rev=new Int32Array(N*N),cyc=new Int32Array(N*N);
const w0=(r)=>Math.max(0,Math.min(d,2*fineAngle(r,V)-d));
const su=(x)=> {
 if(x<=0)return 0;
 // A radius is continuous: round this lower endpoint DOWN.
 let y=Math.floor(Math.sqrt(x));while((y+1)*(y+1)<=x)y++;
 while(y*y>x)y--;
 return y;
};
const weightEdge=(r1,r2)=>finePair(r1,r2,0,1);
function trim(L,H){
 for(let i=1;i<N;i++){
   L[i]=Math.max(L[i],L[i-1]);H[N-i-1]=Math.min(H[N-i-1],H[N-i]);
 }
 for(let i=0;i<N;i++)if(L[i]>H[i])return 0;
 if(H[0]*H[0]+H[1]*H[1]<(4*QX*QX) )return 1;
 if(!direct&&!alternate){
   L[1]=Math.max(L[1],su((4*QX*QX)-H[0]*H[0]));
   L[0]=Math.max(L[0],su((4*QX*QX)-H[1]*H[1]));
 }
 for(let i=1;i<N;i++)L[i]=Math.max(L[i],L[i-1]);
 // weight-budget monotone integer lower cells; singleton endpoints included
 let usage=m*d;
 for(let i=0;i<k;i++)usage+=w0(L[i]);
 if(usage>TURN)return 2;
 for(let i=0;i<k;i++){
   const cap0=TURN-usage+w0(L[i]);
   if(w0(H[i])<=cap0)continue;
   let lo=L[i],hi=H[i];
   while(hi-lo>1){const z=(hi+lo)>>1;if(w0(z)>cap0)hi=z;else lo=z;}
   // r at or above hi impossible by monotonicity; keep hi closed for safety.
   H[i]=Math.min(H[i],hi);
 }
 for(let i=1;i<N;i++)H[N-i-1]=Math.min(H[N-i-1],H[N-i]);
 for(let i=0;i<N;i++){
   if(L[i]>H[i])return 0;
   M[i*N+i]=finePair(L,H,i,i);
   rev[i*N+i]=M[i*N+i];
   for(let j=i+1;j<N;j++){
      M[i*N+j]=finePair(L,H,i,j);
      if(M[i*N+j]>TURN/2)return 3;
   }
 }
 for(let w=1;w<N;w++)for(let i=0;i+w<N;i++){
    const j=i+w,z=i*N+j;
    rev[z]=2*M[z]+(w===1?0:rev[z+N-1]);
    if(rev[z]>TURN)return 4;
    if(w===1)cyc[z]=2*M[z];
    else if(w===2)cyc[z]=M[z]+M[z-1]+M[z+N];
    else cyc[z]=cyc[z+N-1]+M[z]+M[z-1]+M[z+N]-M[z+N-1];
    if(H[j]-L[i]<2*QX&&cyc[z]>TURN)return 5;
 }
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
   const b=M[i*N+j];for(let l=j+1;l<N;l++)if(b+M[j*N+l]+M[i*N+l]>TURN)return 6;
 }
 return -1;
}
function rec(L,H,dep){
 if(terminal)return;
 if(nodes>=budget||ngNodes>=maxAng||Date.now()-begin>runtimeCap){complete=false;terminal=true;return;}
 nodes++;
 let rej=trim(L,H);
 if(rej>=0){count[rej]++;return;}
 let idx=-1,maxw=0, sum=0;
 for(let i=0;i<k;i++){const j=plain?i:k-i-1,w=H[j]-L[j];sum+=w;if(w>maxw){maxw=w;idx=j;}}
 if(maxw<=refThreshold){
   const a=certifyOrder(L,H,acMode);ng++;ngNodes+=a.stateNodes;
   if(!a.answer){count[7]++;return;}
   if(a.stateNodes>graphBudget){cap++;}
   if(maxw<=1){
      residual={L:[...L],H:[...H],result:a};complete=false;terminal=true;return;
   }
 }
 if(idx<0||maxw<=1){residual={L:[...L],H:[...H]};complete=false;terminal=true;return;}
 let mid=(L[idx]+H[idx])>>1;
 if(maxw>stride&&mid>=stride){
   const z = Math.round(mid/stride)*stride;
   if(z>L[idx]&&z<H[idx])mid=z;
 }
 const L0=L.slice(),H1=H.slice();L0[idx]=mid;H1[idx]=mid;
 if(nodes-stamp>10000){console.log("PROGRESS",JSON.stringify({m,nodes,ng,ngNodes,cap,elapsed:Date.now()-begin}));stamp=nodes;}
 rec(L0,H.slice(),dep+1);rec(L,H1,dep+1);
}
const minR=hasOrigin?2*QX:(order===7?2304:QX);
const l=Int32Array.from({length:N},(_,i)=>i>=k?V:minR);
const h=Int32Array.from({length:N},(_,i)=>i>=k?V:J);

l[0]=Math.max(l[0],low0);h[0]=high0;
rec(l,h,0);
console.log(JSON.stringify({order,V,J,m,k,complete,nodes,ng,ngNodes,cap,count:[...count],residual,elapsed:Date.now()-begin,angleQueries:cacheAngle.size}));
if(!complete)process.exitCode=2;

