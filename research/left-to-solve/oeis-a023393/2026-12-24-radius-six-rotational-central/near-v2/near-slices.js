
const fs=require('fs');
const N=28,B=20,U=100,S=1e6,TURN=2*S, LEN=U+1;
const crypto=require("node:crypto");
const raw=fs.readFileSync(process.argv[12]||"T.txt");
if(crypto.createHash("sha256").update(raw).digest("hex")!=="af84c6ba29ee7f429630c2d1fc55f0c512e908552138455e85a03b403d4b4808")throw Error("changed low-angle table");
const T=Int32Array.from(raw.toString("utf8").match(/\d+/g),Number);
const plain=process.argv[13]==="plain";

const d=T[U*LEN+U];
const QX=1000, cacheAngle = new Map();
const denY=1000000n*1000000000n, piU=3141592654n;
const fac=Array.from({length:23},(_,i)=>i===0?1n:0n);
for(let i=1;i<fac.length;i++)fac[i]=fac[i-1]*BigInt(i);
const cons=Array.from({length:12},(_,i)=>((i&1)?-1n:1n)*(fac[22]/fac[2*i])*(denY**BigInt(22-2*i)));
function fineAngle(x,y){
 if(Math.abs(x-y)>=2*QX)return 0;
 if(x+y<=2*QX)return S;
 if(x>y)[x,y]=[y,x];
 const key=x*5001+y;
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
function rfLow(L,i){return i>=13?5000:i===12?3520:L[i]*50;}
function rfHigh(H,i){return i>=13?5000:i===12?3523:Math.min(i<=4?3026:(i<=5?3064:3170),H[i]*50);}
function finePair(L,H,i,j){
 if(i===j){const x=rfHigh(H,i);return fineAngle(x,x);}
 const y=rfHigh(H,j);
 return Math.min(fineAngle(rfLow(L,i),y),fineAngle(Math.min(rfHigh(H,i),y),y));
}

const DA=2*S-15*d, AH=fineAngle(3520,5000), EE=DA+d-2*AH, BB=fineAngle(3170,3170), BA=fineAngle(3170,3523);
if(2*fineAngle(3523,5000)-d<=DA||2*fineAngle(3170,5000)-d<=EE)throw Error("bad analytic cap");
for(const t of [3026,3064]){
 const a=fineAngle(t,5000);
 if(BB+2*a<=2*d+EE||BA+AH+a<=d+DA||(t===3064&&BA+AH+a<=2*d+DA))throw Error("bad fine marker cap");
}


const k=+process.argv[2], m=N-k, budget=+(process.argv[3]||50000), opt=+(process.argv[4]||0);
let nodes=0, alive=0,reasons=new Uint32Array(7),first=null,last=null;
const table=(x,y)=>T[x*LEN+y];
const mat=new Int32Array(N*N);
const r=new Int32Array(N*N);
const a=new Int32Array(N);
const mf=new Int32Array(N*N);
function stuff(L,H,dep){
 let n=0;
 while(n++<30){
  let ch=false;
  for(let i=0;i<N;i++){
   if(i){if(L[i]<L[i-1]){L[i]=L[i-1];ch=true;} if(H[N-i-1]>H[N-i]){H[N-i-1]=H[N-i];ch=true;}}
   if(L[i]>=H[i])return 0;
  }
  if(H[0]+H[1]<2*B||H[12]<65||H[12]+H[11]<=129)return 1; // 13 centers require radius at least 1+sqrt5>3.2
  if(m===15 && L[k-8]>=63)return 1; // archived EIGHT proof for N28 m15, > OR =3.15


  if(m===15 && L[k-1]>=68 && H[k-8]>62){H[k-8]=62;ch=true;}
  if(m===15 && L[k-1]>=69 && H[k-9]>61){H[k-9]=61;ch=true;}
  if(m===15 && (L[k-8]>=H[k-8] || L[k-9]>=H[k-9]))return 4;
  let spentNow=m*d, indiv=new Int32Array(k);
  for(let i=0;i<k;i++){indiv[i]=Math.min(d,Math.max(0,2*table(L[i],U)-d));spentNow+=indiv[i];}
  if(spentNow>TURN)return 4;
  for(let i=0;i<k;i++){
    const cap=TURN-spentNow+indiv[i];
    while(H[i]>L[i]&&Math.min(d,Math.max(0,2*table(H[i]-1,U)-d))>cap){H[i]--;ch=true;}
    if(L[i]>=H[i])return 4;
  }
  if(L[1]<2*B-H[0]){L[1]=2*B-H[0];ch=true;}
  if(L[0]<2*B-H[1]){L[0]=2*B-H[1];ch=true;}
  if(L[0]>=H[0]||L[1]>=H[1])return 1;
  const vals=new Int32Array(N);
  for(let s=2*N-3;s>0;s--){
   let l=Math.max(0,s-N+1), h=s>>1, left=TURN;
   for(let i=l;i<=h;i++){
    const j=s-i;
    const x=i===j?table(H[j],H[j]):2*Math.min(table(L[i],H[j]),table(Math.min(H[i],H[j]),H[j]));
    left-=x;vals[i]=x;
   }
   if(left<0)return 2;
   for(let i=l;i<=h;i++){
    const j=s-i,cap=left+vals[i];
    if(i===j){
     while(L[i]<H[i]&&table(L[i]+1,L[i]+1)>cap){L[i]++;ch=true;}
    }else{
     while(L[j]<H[j]&&2*Math.min(table(L[i],L[j]+1),table(Math.min(H[i],L[j]+1),L[j]+1))>cap){L[j]++;ch=true;}
     while(L[i]<H[i]&&2*Math.min(table(L[i],H[j]),table(L[i]+1,H[j]))>cap){L[i]++;ch=true;}
     while(H[i]>L[i]&&2*Math.min(table(H[i]-1,H[j]),table(H[i],H[j]))>cap){H[i]--;ch=true;}
    }
    if(L[i]>=H[i]||L[j]>=H[j])return 0;
   }
  }
  if(!ch)break;
 }
 for(let i=0;i<N;i++) for(let j=i+1;j<N;j++){
  mat[i*N+j]=finePair(L,H,i,j);
 }
 for(let w=1;w<N;w++) for(let i=0;i+w<N;i++){
  const j=i+w, z=i*N+j;
  if(w===1)r[z]=2*mat[z];
  else if(w===2)r[z]=mat[z]+mat[z-1]+mat[z+N];
  else r[z]=r[z+N-1]+mat[z]+mat[z-1]+mat[z+N]-mat[z+N-1];
  if(H[j]-L[i]<2*B&&r[z]>TURN) return 3;
 }
 let spent=m*d;
 for(let i=0;i<k;i++){
   a[i]=Math.min(table(L[i],U),table(H[i],U));
   spent+=Math.max(0,2*a[i]-d);
 }
 if(spent>TURN)return 4;
 if(!(opt&1))return -1;
 for(let bi=0;bi<k-1;bi++){
  if(L[bi]<45&&H[bi]>L[bi]+2)continue;
  if(dep<100 && (dep%3) && (H[bi]-L[bi])>3 )continue;
  let smallest=1e9;
  for(let j=bi+1;j<k;j++)smallest=Math.min(smallest,mat[bi*N+j]);
  if(smallest===0)continue;
  const count=k-bi,np=k;
  for(let u=6;u>=1;u--){ // lambda = floor(u d/6), bounded below d
   const ell=Math.floor(u*d/6);
   let total=2*ell*m;
   for(let i=bi;i<k;i++)for(let j=i+1;j<k;j++){
     const M=mat[i*N+j], A=a[i]+a[j];
     let q=Math.min(m,Math.max(1,Math.floor((M-A)/d)+1));
     let v=Math.min(M,Math.max(M,A+(q-1)*d)-ell*q);
     if(q<m) v=Math.min(v,Math.max(M,A+q*d)-ell*(q+1));
     mf[i*N+j]=mf[j*N+i]=v;
   }
   for(let i=bi;i<k;i++){
    let f=1e9, g=1e9;
    for(let j=bi;j<k;j++) if(i!==j){const w=mf[i*N+j];if(w<=f){g=f;f=w;}else if(w<g)g=w;}
    total+=count===2?2*f:f+g;
   }
   if(total>2*TURN)return 5;
  }
 }
 return -1;
}
let l=Int32Array.from({length:N},(_,i)=>i>=k?99:(i===0?0:20));
let h=Int32Array.from({length:N},(_,i)=>i>=k?100:(m===15&&i<=k-8?63:84));

const circ=2e6;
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
let slotCaps=null, minA=null;
function acDomains(X,P,R,dup,type,anchor){
 const s=R.length,n=P.length;
 const A=[];
 const ar=P.indexOf(anchor);
 let memo=new Map();
 let slot=0, slots=[0];
 for(let g=1;g<=n;g++){if(P[g-1]>=k&&g>1)slot++; slots.push(slot);}
 for(let t=0;t<s;t++){
   const lab=R[t], id=type(lab);
   if(memo.has(id)){A.push(memo.get(id));continue;}
   let lower=dup[id]===undefined?1:P.indexOf(dup[id])+1;
   const d=findpos(X,P,lab,lower,n);
   if(!d.length)return null;
   const C=d.map(g=>[g,...phWindow(X,P,lab,g,0),...phWindow(X,P,lab,g,ar),slots[g]]);
   A.push(C);memo.set(id,C);
 }
 let changed=true,loop=0;
 while(changed&&loop++<6){
   changed=false;
   for(let i=0;i<s;i++)for(let j=0;j<s;j++)if(i!==j){
     const ord=type(R[i])===type(R[j])?(i<j?1:-1):0;
     const th=W[R[i]*N+R[j]], req=th+minA[R[i]]+minA[R[j]];
     let Ci=A[i],Cj=A[j],newI=null;
     // only instantiate a narrowed array on the first unsupported candidate
     for(let u=0;u<Ci.length;u++){
        let ok=false;
        for(let v=0;v<Cj.length;v++)if(req<=slotCaps[Ci[u][5]*m+Cj[v][5]]&&isCompat(Ci[u],Cj[v],th,ord)){ok=true;break;}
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

 minA=Int32Array.from({length:k},(_,i)=>finePair(L,H,i,k));
 const delta=circ-m*d, E=delta-Math.max(0,2*minA[k-1]-d);
 slotCaps=new Int32Array(m*m);
 for(let p=0;p<m;p++)for(let q=p;q<m;q++){
   const u=(q-p+1)*d+(p===0?delta:E), v=(m-(q-p)+1)*d+delta;
   slotCaps[p*m+q]=slotCaps[q*m+p]=p===q?u:Math.min(u,v);
 }
 const seeds=Array.from({length:m},(_,i)=>k+i);
 let D=new Int32Array(m*m);
 for(let i=0;i<m;i++) for(let j=0;j<m;j++){
  D[i*m+j]=((j-i+m)%m)*d-(j<i?circ:0);
 }
 // D is exact closure for m equal outer points with all directed gaps >= d.
 const anchor=k-1;
 D=one(D,seeds,1,anchor);
 stateNodes=0;
 if(D===null)return {answer:false,witness:null,stateNodes:0};
 seeds.splice(1,0,anchor);
 const remain=Array.from({length:k-1},(_,i)=>k-2-i);

 const ty=Int32Array.from({length:k},(_,i)=>i);
 for(let i=0;i<k-1;i++)for(let j=0;j<i;j++){
   if(rfLow(L,i)!==rfLow(L,j)||rfHigh(H,i)!==rfHigh(H,j)||minA[i]!==minA[j])continue;
   let ok=true;
   for(let u=0;u<N;u++)if(u!==i&&u!==j&&W[i*N+u]!==W[j*N+u]){ok=false;break;}
   if(ok){ty[i]=ty[j];break;}
 }
 const type=(n)=>ty[n];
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
     C=findpos(X,P,ix,lower,upper);
     if(C.length===0)return false;
     if(!BG||C.length<BG.length){ bi=ii;BG=C;if(C.length===1)break; }
   }
   }
   const lab=R[bi],nr=R.filter((_,i)=>i!==bi), nd={...dup,[type(lab)]:lab};
   for(const g of BG){
    const Y=one(X,P,g,lab); if(Y===null)throw Error('wrong findpos');
    const Q=P.slice();Q.splice(g,0,lab);
    if(inner(Y,Q,nr,nd))return true;
   }
   return false;
 }
 const answer=inner(D,seeds,remain,used);
 return {answer,witness,stateNodes};
}

if(process.argv[8])l[k-1]=+process.argv[8];
if(process.argv[9])h[k-1]=+process.argv[9];

if(k!==13||l[12]!==70)throw Error("wrong near branch");
for(let i=0;i<12;i++)h[i]=Math.min(h[i],64);
h[12]=71;h[5]=Math.min(h[5],62);h[4]=Math.min(h[4],61);
if(+process.argv[10]>=0)l[0]=+process.argv[10];
if(+process.argv[11]>0)h[0]=+process.argv[11];
const elapsed=Date.now();
let ang=0,angN=0,angCut=0,angBudget=0,lastOut=0,cover=[];
let graphLimit=+process.argv[5]||500000000;
let stopped = 0;
let unresolved = 0;
let nGraphW=+process.argv[6]||1, maxAlive=+process.argv[7]||4;
function recNew(L,H,dep){
 if(nodes>=budget||angN>=graphLimit||alive>=maxAlive){stopped++;return;}
 nodes++;
 const rej=stuff(L,H,dep);
 if(rej>=0){reasons[rej]++;return;}
 let ix=-1, w=1;
 for(let t=0;t<k;t++){
   const i=plain?t:k-1-t;
   if(H[i]-L[i]>w){ix=i;w=H[i]-L[i];}
 }
 if(w<=nGraphW){
    const c=certifyOrder(L,H,plain?1:3);ang++;
    angN+=c.stateNodes??0;
    if(c.answer===false){reasons[6]++;angCut++;return;}
    if(c.stateNodes>graphBudget)angBudget++;
    if(ix===-1) {
      alive++; if(c.witness===null)unresolved++; if(first===null)first=[...L];last=[...L];
      cover.push([L.slice(0,k),H.slice(0,k),c.witness]);
      console.log("ALIVE",alive,nodes,ang,angN,[...L.slice(0,k)],c.stateNodes, c.witness?.map(j=>[...j]));
      return;
    }
 }
 if(nodes-lastOut>10000&&Date.now()-elapsed>5000){console.log("PROGRESS",{k,nodes,alive,ang,angN,angCut,ms:Date.now()-elapsed});lastOut=nodes;}
 let mid=(L[ix]+H[ix])>>1,L0=L.slice(), H1=H.slice(); L0[ix]=mid;H1[ix]=mid;
 recNew(L0,H.slice(),dep+1);recNew(L,H1,dep+1);
}
recNew(l,h,0);
const closed=stopped===0&&alive===0;
console.log(JSON.stringify({k,m,budget,nodes,alive,d,opt,first,last,reasons:[...reasons],ang,angN,angCut,angBudget,stopped,unresolved,closed,ms:Date.now()-elapsed}));
if(!closed)process.exitCode=2;
