const log=[];const console={log:(...x)=>log.push(x)};
const process={argv:cfg.argv,env:cfg.env};delete cfg.argv;
const order=+process.argv[14]||2;
if(![2,3,7].includes(order))throw Error("unneeded order");
const hasOrigin=28%order===1;
const N=(28-(hasOrigin?1:0))/order,B=20,U=100,S=1e6,TURN=Math.ceil(2*S/order),LEN=U+1;
const plain=process.argv[13]==="plain";
const direct=process.argv[13]==="direct";
const alternate=process.argv[13]==="alternate";


const QX=1000, V=+process.argv[15]||5005, J=Math.floor((V*V-4*QX*QX+V-1)/V), cacheAngle = new Map();

const denY=1000000n*1000000000n, piU=3141592654n;
const fac=Array.from({length:7},(_,i)=>i===0?1n:0n);
for(let i=1;i<fac.length;i++)fac[i]=fac[i-1]*BigInt(i);
const cons=Array.from({length:4},(_,i)=>((i&1)?-1n:1n)*(fac[6]/fac[2*i])*(denY**BigInt(6-2*i)));
function fineAngle(x,y){
 if(Math.abs(x-y)>=2*QX)return 0;
 if(x>y)[x,y]=[y,x];
 const key=x*(V+1)+y;
 if(cacheAngle.has(key))return cacheAngle.get(key);
 const minFac=BigInt(x*x+y*y-4*QX*QX)*fac[6]*denY**6n, mul=BigInt(2*x*y);
 let t=Math.max(0,Math.floor(Math.acos((x*x+y*y-4*QX*QX)/(2*x*y))*S/Math.PI)-1);
 t=Math.min(t, S-1);
 if(!Number.isSafeInteger(t)||t<0||BigInt(t)*piU>=3141592653n*BigInt(S)){
   throw Error("invalid finite Taylor argument");
 }
 while(t>0){
    const z=(BigInt(t)*piU)**2n;
    let p=0n;
    for(let j=3;j>=0;j--)p=p*z+cons[j];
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
 if(i===j)return Math.min(fineAngle(y,y),fineAngle(rfLow(L,i),y));
 return Math.min(fineAngle(rfLow(L,i),y),fineAngle(Math.min(rfHigh(H,i),y),y));
}

const pinMemo=new Map();
function fineUpper(a,b) {
 if(a>b)[a,b]=[b,a];
 if(b-a>=2000)return 0;
 const key=a*(V+1)+b;
 if(pinMemo.has(key))return pinMemo.get(key);
 const den=10n**15n, piL=3141592653n, m=40320n;
 const c0=m*den**8n,c1=-20160n*den**6n,c2=1680n*den**4n,c3=-56n*den**2n,c4=1n;
 const cl=BigInt(a*a+b*b-4000000)*c0, qr=BigInt(2*a*b);
 let k=Math.ceil(Math.acos((a*a+b*b-4000000)/(2*a*b))*1000000/Math.PI)+1;
 for(;k<500000;k++){
   const z=(piL*BigInt(k))**2n;
   if(qr*(c0+z*(c1+z*(c2+z*(c3+z*c4))))<=cl)break;
 }
 if(k>=500000)throw Error("unexpected acute chord");
 pinMemo.set(key,k);return k;
}

const sinMemo=new Map();
function angleSilhouette(b){
 if(b<=2000)return 500000;
 if(sinMemo.has(b))return sinMemo.get(b);
 const F=10n**15n, K=3141592653n, M=5040n;
 const z0=M*F**6n,z1=-840n*F**4n,z2=42n*F**2n,z3=-1n;
 const r=2000n*M*F**7n, bt=BigInt(b);
 let k=Math.min(500000,Math.ceil(Math.asin(2000/b)*C0/Math.PI)+1);
 for(;k<500000;k++){
   const x=BigInt(k)*K,z=x*x;
   if(bt*x*(z0+z*(z1+z*(z2+z*z3)))>=r)break;
 }
 sinMemo.set(b,k);return k;
}
const C0=1000000;
function arcUpper(L,H,i,j) {
 const a=H[i],h=j>=k?V:H[j],l=j>=k?V:L[j];
 if(h*h-L[i]*L[i]<=4000000||l-a>2000)return -1;
 let lo=Math.max(l,Math.floor(Math.sqrt(4000000+L[i]*L[i])));
 while(lo*lo>4000000+L[i]*L[i]&&lo>l)lo--;
 if(lo>=a&&lo*lo-a*a>=4000000)return fineUpper(a,lo);
 return angleSilhouette(lo);
}
function addW(X,n,i,j,w){
 const z=X[i*n+j];
 if(w<=z)return X;
 if(X[j*n+i]+w>0)return null;
 const M=new Int32Array(X);
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)M[a*n+b]=Math.max(X[a*n+b],X[a*n+i]+w+X[j*n+b]);
 return M;
}
function contactCheck(X,P,L,H,limit,maxB=3000) {
 const n=P.length,cur=[];
 for(let i=0;i<limit;i++){
  const a=P.indexOf(i);if(a<0)continue;
  const b=[];
  for(let j=i+1;j<N;j++){
   const q=arcUpper(L,H,i,j);if(q<0)continue;
   const u=P.indexOf(j);if(u<0){b.push(null);continue;}
   const s=Math.min(a,u),t=Math.max(a,u);
   if(X[s*n+t]<=q)b.push([t,s,-q]);
   if(-X[t*n+s]>=C0-q)b.push([s,t,C0-q]);
  }
  if(!b.length)return {ok:false,visits:0,empty:i};
  if(b.includes(null))continue;
  if(b.some(([i,j,x])=>X[i*n+j]>=x))continue;
  cur.push(b);
 }
 cur.sort((a,b)=>a.length-b.length);
 let visits=0;
 function go(D,j){
  if(++visits>maxB)return true;
  if(j===cur.length)return true;
  for(const [a,b,w] of cur[j]){
   const Y=addW(D,n,a,b,w);
   if(Y&&go(Y,j+1))return true;
  }
  return false;
 }
 return {ok:go(X,0),visits,empty:null};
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

function certifyOrder(L,H,mode=3,pin=false,contactLimit=0) {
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
   if(pin){
     const n=seeds.length, e=-fineUpper(H[anchor],V);
     if(D[1]+e>0)return {answer:false,witness:null,stateNodes:0, pinCut:true};
     if(e>D[n]){
       const Z=new Int32Array(D);
       for(let i=0;i<n;i++)for(let j=0;j<n;j++)D[i*n+j]=Math.max(Z[i*n+j],Z[i*n+1]+e+Z[j]);
     }
   }
 }else{
   D=new Int32Array(1);
   seeds.push(anchor);
 }
 stateNodes=0;
 const remain=Array.from({length:k-1},(_,i)=>k-2-i);

 const ty=Int32Array.from({length:k},(_,i)=>i);
 for(let i=0;!contactLimit&&i<k-1;i++)for(let j=0;j<i;j++){
  if(L[i]!==L[j]||H[i]!==H[j])continue;
  let eq=true;
  for(let u=0;u<N;u++)if(u!==i&&u!==j&&W[i*N+u]!==W[j*N+u]){eq=false;break;}
  if(eq){ty[i]=ty[j];break;}
 }
 const type=n=>ty[n];

 const used={};
 let witness=null,nvisit=0,contactCalls=0,contactCuts=0,contactStates=0,fullCount=0;
 function inner(X,P,R,dup){
   if(++stateNodes>graphBudget)return true;
   if(R.length===0)fullCount++;
   if(contactLimit&&(R.length<=2)){
     const cr=contactCheck(X,P,L,H,contactLimit);
     contactStates+=cr.visits;contactCalls++;
     if(!cr.ok){contactCuts++;return false;}
   }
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
 return {answer,witness,stateNodes,contactCalls,contactCuts,contactStates,fullCount};
}

function gapClosure(L,H) {
 const A=Array.from({length:k+1},(_,i)=>Array.from({length:k+1},(_,j)=>
  i===k&&j===k?d:finePair(L,H,Math.min(i,j),Math.max(i,j))));
 const O=k;const top=(1<<k)-1;const cap=TURN-(m-1)*d;
 const types=Array.from({length:k},(_,a)=>a);
 if(process.env.GAP_DEDUPE)for(let a=0;a<k;a++)for(let b=0;b<a;b++)
   if(L[a]===L[b]&&H[a]===H[b]&&A[a].every((v,i)=>i===a||i===b||v===A[b][i])){
      types[a]=types[b];break;
   }
 const shape=z=>z.map(v=>types[v]).join(",");
 const seenGroups=new Set();
 function path(P){
  const D=[0];
  for(let i=1;i<P.length;i++){let u=0;for(let j=0;j<i;j++)u=Math.max(u,D[j]+A[P[j]][P[i]]);D.push(u);}
  return D[D.length-1];
 }
 const opts=Array.from({length:1<<k},()=>[]),min=Array(1<<k).fill(15000000);
 let visits=0;
 function build(P,D,mask){
  visits++;
  let e=d;
  for(let j=0;j<P.length;j++)e=Math.max(e,D[j]+A[P[j]][O]);
  if(e>cap)return;
  opts[mask].push([P,e]);min[mask]=Math.min(min[mask],e);
  for(let j=0;j<k;j++)if(!(mask&(1<<j))){
   let a=A[O][j];for(let i=0;i<P.length;i++)a=Math.max(a,D[i]+A[P[i]][j]);
   build([...P,j],[...D,a],mask|(1<<j));
  }
 }
 build([],[],0);

 if(process.env.GAP_HALL){
   const one=Array.from({length:k},(_,i)=>min[1<<i]);
   const subtotal=Array(1<<k).fill(0);
   for(let u=1;u<=top;u++){
    const bit=u&-u;const i=31-Math.clz32(bit);
    subtotal[u]=subtotal[u^bit]+one[i]-d;
   }
   const bound=m*d+subtotal[top],slack=TURN-bound;
   let ok=true;
   for(let u=0;u<=top;u++)if(opts[u].length&&min[u]<d+subtotal[u]){ok=false;break;}
   if(ok&&slack<0)return {kind:"HALL-base",bound,slack,visits};
   if(ok){
    const protected=[];
    for(let i=0;i<k;i++){
     let good=true;
     for(let u=0;u<=top;u++)if((u&(1<<i))&&(u&(u-1))&&opts[u].length&&min[u]-(d+subtotal[u])<=slack){good=false;break;}
     if(good)protected.push(i);
    }
    const E=protected.map(i=>protected.map(j=>path([O,i,O,j,O])-one[i]-one[j]));
    const need=Math.floor(m/2)+1, Q=[];
    function select(start){
     if(Q.length>=need)return Q.map(j=>protected[j]);
     for(let q=start;q<protected.length;q++)if(Q.every(j=>E[j][q]>slack&&E[q][j]>slack)){
      Q.push(q);const a=select(q+1);if(a)return a;Q.pop();
     }
     return null;
    }
    const H=select(0);
    if(H)return {kind:"HALL",bound,slack,visits,protected,independent:H};
   }
 }
 

 const dps=Array.from({length:m+1},()=>Array(1<<k).fill(15000000));dps[0][0]=0;
 for(let g=1;g<=m;g++)for(let mask=0;mask<=top;mask++){
  for(let v=mask;;v=(v-1)&mask){
   dps[g][mask]=Math.min(dps[g][mask],dps[g-1][mask^v]+min[v]);
   if(v===0)break;
  }
 }
 if(dps[m][top]>TURN)return {kind:"DP",base:dps[m][top],visits,groupings:0,tours:0};
 let groupings=0,tours=0,adjFail=0,tripleFail=0,windowFail=0,fullFail=0,search=0, maxSlack=0;
 let residual=null;
 function outer(used,B,total){
  search++;
  if(search>1000){residual={cap:true};return false;}
  const remaining=used^top;
  if(total+dps[m-B.length][remaining]>TURN)return true;
  if(!remaining){
   if(process.env.GAP_DEDUPE){
     const f=B.map(([z])=>shape(z)).sort().join("|");
     if(seenGroups.has(f))return true;
     seenGroups.add(f);
   }
   ++groupings;
   const C=B.concat(Array.from({length:m-B.length},()=>[[],d]));
   const slack=TURN-C.reduce((s,v)=>s+v[1],0);maxSlack=Math.max(maxSlack,slack);
   const mat=C.map(([,u],i)=>C.map(([,v],j)=>i===j?0:path([O,...C[i][0],O,...C[j][0],O])-u-v));
   const all=(1<<m)-1;const vals=Array.from({length:1<<m},()=>Array(m).fill(15000000));vals[1][0]=0;
   for(let S=1;S<=all;S+=2)for(let a=0;a<m;a++){
    if(vals[S][a]>2*slack)continue;
    for(let b=1;b<m;b++)if(!(S&(1<<b))&&mat[a][b]<=slack){
      const M=S|(1<<b),p=vals[S][a]+mat[a][b];if(p<vals[M][b])vals[M][b]=p;
    }
   }
   if(!vals[all].some((v,a)=>mat[a][0]<=slack&&v+mat[a][0]<=2*slack)){adjFail++;return true;}
   // A surviving two-gap cycle still has to satisfy every 3-gap local residual.
   const E=new Map();
   const triple=(a,b,c)=>{
    const id=(a*m+b)*m+c;if(E.has(id))return E.get(id);
    const x=path([O,...C[a][0],O,...C[b][0],O,...C[c][0],O])-C[a][1]-C[b][1]-C[c][1];
    E.set(id,x);return x;
   };
   function tour(S,P,u,v){
    if(S===all){
     const a=P[P.length-1],b=P[P.length-2],f=P[0],g=P[1];
     if(mat[a][f]>slack||u+mat[a][f]>2*slack)return true;
     const x=triple(b,a,f),y=triple(a,f,g);
     if(x>slack||y>slack||v+x+y>3*slack)return true;

     if(process.env.GAP_WINDOWS){
      const W=Array.from({length:m},()=>new Int32Array(m));
      for(let i=0;i<m;i++){
        let P0=[O],acc=0;
        for(let t=1;t<m;t++){
          const j=(i+t-1)%m;
          P0.push(...C[P[j]][0],O); acc+=C[P[j]][1];
          const e=path(P0)-acc;
          if(e>slack){windowFail++;return true;}
          W[i][(i+t)%m]=e-((i+t)>=m?slack:0);
        }
      }
      for(let k0=0;k0<m;k0++)for(let i=0;i<m;i++)for(let j=0;j<m;j++){
        W[i][j]=Math.max(W[i][j],W[i][k0]+W[k0][j]);
        if(W[i][i]>0){windowFail++;return true;}
      }
     }
     if(process.env.GAP_WINDOWS==="full"){
      const U=P.flatMap(j=>[O,...C[j][0]]);
      const n0=U.length;
      const W=U.map((a,i)=>U.map((b,j)=>i===j?0:A[a][b]-(i>j?TURN:0)));
      for(let k0=0;k0<n0;k0++)for(let i=0;i<n0;i++)for(let j=0;j<n0;j++){
        W[i][j]=Math.max(W[i][j],W[i][k0]+W[k0][j]);
        if(W[i][i]>0){fullFail++;return true;}
      }
     }
     tours++;
     residual={P,C,slack,u:u+mat[a][f],v:v+x+y};
     return false;
    }
    const a=P[P.length-1],b=P[P.length-2];
    const seen=new Set();
    for(let j=1;j<m;j++)if(!(S&(1<<j))){
     const name=shape(C[j][0]);if(seen.has(name))continue;seen.add(name);
     const q=mat[a][j];if(q>slack||u+q>2*slack)continue;
     const x=P.length>=2?triple(b,a,j):0;
     if(x>slack||v+x>3*slack)continue;
     if(!tour(S|(1<<j),P.concat([j]),u+q,v+x))return false;
    }
    return true;
   }
   if(tour(1,[0],0,0,0)){tripleFail++;return true;}
   return false;
  }
  if(B.length>=m)return true;
  const bit=remaining&-remaining;
  const siblings=new Set();
  for(let v=remaining;v;v=(v-1)&remaining)if(v&bit){
    if(total+min[v]+dps[m-B.length-1][remaining^v]>TURN)continue;
    for(const x of opts[v]){
      const word=shape(x[0]);if(siblings.has(word))continue;siblings.add(word);
      if(!outer(used|v,B.concat([x]),total+x[1]))return false;
    }
  }
  return true;
 }
 const closed=outer(0,[],0);
 return {kind:closed?"GAP-X":"open",base:dps[m][top],visits,groupings,tours,adjFail,tripleFail,windowFail,fullFail,search,maxSlack,residual};
}
const refThreshold=+(process.argv[5]||100), maxAng=+(process.argv[6]||5000000);
const noprune=+(process.argv[7]||0);
const low0=+(process.argv[8]||QX),high0=+(process.argv[9]||J);
const stride=+(process.argv[10]||50),runtimeCap=+(process.argv[11]||600000);
let testG=0, sumF=0, sumWin=0, sumAdj=0, sumTriple=0,nodes=0,ng=0,ngNodes=0,ls=0,cap=0,residual=null,complete=true, count=new Uint32Array(13);
let begin=Date.now(),stamp=0,terminal=false;const pending=[];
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

const Qinf=30000000;
const hU=new Int32Array(N+1), hV=new Int32Array(N+1);
const hP=new Int32Array(N+1), hW=new Int32Array(N+1);
const minv=new Int32Array(N+1),vis=new Uint8Array(N+1);
let assignments=0, scoreSeen=0, trialCalls=0;

let certLast=null, certGraphStates=0, certMax=0, graphCertRows=0;
function preserveAngular(L,H){
 const G=new Map(), labels=[],byType=[], count=[];
 for(let i=0;i<N;i++){
  const key=L[i]*(V+1)+H[i];
  if(!G.has(key)){G.set(key,G.size);byType.push(i);count.push(0);}
  const k=G.get(key);labels.push(k);count[k]++;
 }
 const z=G.size;
 const w=Array.from({length:z},(_,i)=>Array(z).fill(-1));
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
   const a=labels[i],b=labels[j],k=Math.min(i,j),l=Math.max(i,j);
   const th=finePair(L,H,k,l);
   if(w[a][b]>=0 && w[a][b]!==th)throw Error("unequal type rows");
   w[a][b]=w[b][a]=th;
 }
 for(let i=0;i<z;i++)if(w[i][i]<0)w[i][i]=0;
 const swap=(a,b)=>w[a][b];
 function orderCandidate(opt){
  if(opt===0)return labels.slice();
  if(opt===1)return labels.slice().reverse();
  const left=labels.slice(),used=[];
  while(left.length){
    let bi=0,bg=-1;
    for(let i=0;i<left.length;i++){
     let a=left[i];
     let s=0;
     for(const b of (used.length?used:left))s+=swap(a,b);
     if(s>bg){bi=i;bg=s;}
    }
    used.push(left.splice(bi,1)[0]);
  }
  return used;
 }
 function verify(todo,cap){
  let nodes=0, cuts=0, over=false;
  function go(P,D,k){
    if(++nodes>cap){over=true;return;}
    if(k===todo.length)throw Error('unexpected reachable angle order '+P.join(','));
    const x=todo[k],n=P.length,mm=n+1;
    let last=null;
    for(let g=0;g<=n;g++){
      const PP=P.slice();PP.splice(g,0,x);
      const q=PP.join(',');
      if(last===q)continue;
      last=q;
      const Y=new Int32Array(mm*mm);
      for(let i=0;i<n;i++){
        const a=i+(i>=g?1:0),th=w[P[i]][x];
        Y[a*mm+g]=th-(a>g?TURN:0);
        Y[g*mm+a]=th-(a<g?TURN:0);
        for(let j=0;j<n;j++)Y[a*mm+j+(j>=g?1:0)]=D[i*n+j];
      }
      // An exact Floyd check after every insertion; all old constraints retained.
      let fail=false;
      for(let t=0;t<mm&&!fail;t++)for(let i=0;i<mm&&!fail;i++)for(let j=0;j<mm;j++){
        const v=Y[i*mm+t]+Y[t*mm+j];if(v>Y[i*mm+j])Y[i*mm+j]=v;
        if(Y[i*mm+i]>0){fail=true;break;}
      }
      if(fail){cuts++;continue;}
      go(PP,Y,k+1);if(over)return;
    }
  }
  go([],new Int32Array(0),0);
  return {todo,nodes,cuts,over};
 }
 let best=null;
 for(let mode=0;mode<3;mode++){
   const q=verify(orderCandidate(mode),best===null?30000:Math.max(2,best.nodes-1));
   if(!q.over&&(best===null||q.nodes<best.nodes)){best=q;if(best.nodes<=8)break;}
 }
 if(best===null)throw Error("order checker resource cap");
 certGraphStates+=best.nodes;certMax=Math.max(certMax,best.nodes);graphCertRows++;
 return ["g",labels,w,best.todo];
}

function matching(lo,hi){
 const n=hi-lo+1;
 hU.fill(0);hV.fill(0);hP.fill(0);hW.fill(0);
 for(let ii=1;ii<=n;ii++){
  hP[0]=ii;
  minv.fill(Qinf);vis.fill(0);
  let j0=0;
  do{
   vis[j0]=1;
   const i0=hP[j0];
   let d=Qinf,j1=0;
   for(let j=1;j<=n;j++)if(!vis[j]){
    let base=Qinf/2;
    if(i0!==j){
     let a=lo+i0-1,b=lo+j-1;if(a>b)[a,b]=[b,a];
     base=M[a*N+b];
    }
    const z=base-hU[i0]-hV[j];
    if(z<minv[j]){ minv[j]=z;hW[j]=j0; }
    if(minv[j]<d){d=minv[j];j1=j;}
   }
   for(let j=0;j<=n;j++){
    if(vis[j]){hU[hP[j]]+=d;hV[j]-=d;}
    else minv[j]-=d;
   }
   j0=j1;
  }while(hP[j0]!==0);
  do {const j1=hW[j0];hP[j0]=hP[j1];j0=j1;}while(j0);
 }
 assignments++;
 const x=-hV[0];
 for(let i=1;i<=n;i++)for(let j=1;j<=n;j++)if(i!==j){
  let a=lo+i-1,b=lo+j-1;if(a>b)[a,b]=[b,a];
  if(hU[i]+hV[j]>M[a*N+b])throw Error("invalid integer dual");
 }
 let s=0;for(let i=1;i<=n;i++)s+=hU[i]+hV[i];
 if(s!==x)throw Error("dual value mismatch");
 return x;
}
function cheap(lo,hi){
 const n=hi-lo+1;
 let sum=0;
 for(let i=lo;i<=hi;i++){
  let u=Qinf,v=Qinf;
  for(let j=lo;j<=hi;j++)if(i!==j){
   const w=M[Math.min(i,j)*N+Math.max(i,j)];
   if(w<=u){v=u;u=w;}else if(w<v)v=w;
  }
  sum+=n===2?2*u:u+v;
 }
 return sum>2*TURN;
}

let lowerSteps=0,upperSteps=0,wcalls=0,wstates=0,wcut=0,gClosed=0;

function guidedScore(L,H,P){
 if(!P)return 0;
 const n=P.length;
 const A=P.map((x,i)=>P.map((y,j)=>i===j?0:finePair(L,H,Math.min(x,y),Math.max(x,y))-(i>j?circ:0)));
 let hi=0;
 for(let k=0;k<n;k++)for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  const q=A[i][k]+A[k][j];if(q>A[i][j])A[i][j]=q;
  if(i===j&&A[i][j]>0){gClosed++;return 100000+Math.min(100000,A[i][j])*3;}
 }
 return 0;
}

function squeeze(L,H){
 for(let turn=0;turn<3;turn++){
  let changed=false;
  // Consequence of the opposite separation inequalities for the two smallest radii.
  for(let i=0;i<2;i++){
   let want=su(4000000-H[1-i]*H[1-i]);
   if(want>L[i]){
    if(want**2+H[1-i]**2>4000000)throw Error("invalid squared-radius contraction");
    L[i]=want;changed=true;lowerSteps++;
   }
  }
  for(let i=1;i<N;i++)L[i]=Math.max(L[i],L[i-1]);
  if(L.some((x,i)=>x>H[i]))return false;
  let usage=m*d;for(let j=0;j<k;j++)usage+=w0(L[j]);
  if(usage>TURN)return true;
  function u(i,p){
   let q=m*d;
   for(let j=0;j<k;j++)q+=w0(j>=i?Math.max(L[j],p):L[j]);
   return q;
  }
  for(let i=0;i<k;i++){
   if(H[i]<=L[i]||u(i,H[i])<=TURN)continue;
   let lo=L[i],hi=H[i];
   while(hi-lo>1){let p=(lo+hi)>>1;if(u(i,p)>TURN)hi=p;else lo=p;}
   if(hi<H[i]){
    if(u(i,hi)<=TURN)throw Error("invalid weighted bound contraction");
    H[i]=hi;changed=true;upperSteps++;
   }
  }
  for(let i=N-2;i>=0;i--)H[i]=Math.min(H[i],H[i+1]);
  if(L.some((x,i)=>x>H[i]))return false;
  if(!changed)return true;
 }
 return true;
}

function saturateC(L,H) {
 const ceilSqrt=(x)=>{if(x<=0)return 0;let a=Math.floor(Math.sqrt(x));while(a*a<x)a++;while((a-1)*(a-1)>=x)a--;return a;};
 for(let z=0;z<2;z++){
  for(let i=0;i<k;i++){
   let lo=V, hi=0,bt=0;
   for(let j=i+1;j<=k;j++){
    const lj=rfLow(L,j), hj=rfHigh(H,j);
    if(hj*hj-L[i]*L[i]<=4000000||lj-H[i]>2000)continue;
    lo=Math.min(lo,lj-2000);hi=Math.max(hi,hj*hj-4000000);bt++;
   }
   if(!bt)return false;
   L[i]=Math.max(L[i],lo);H[i]=Math.min(H[i],ceilSqrt(hi));
  }
  for(let i=1;i<k;i++)L[i]=Math.max(L[i],L[i-1]);
  for(let i=k-2;i>=0;i--)H[i]=Math.min(H[i],H[i+1]);
  if(L.some((v,i)=>v>H[i]))return false;
 }
 return true;
}

function trim(L,H){
 scoreSeen=0;
 for(let i=1;i<N;i++){L[i]=Math.max(L[i],L[i-1]);H[N-i-1]=Math.min(H[N-i-1],H[N-i]);}
 if(L.some((v,i)=>v>H[i])){certLast=["e"];return 0;}
 if(process.env.CONTACT && !saturateC(L,H)){certLast=["bc"];return 0;}
 if(process.env.CONTRACT&&!squeeze(L,H)){certLast=["e"];return 0;}
 if(H[0]**2+H[1]**2<4000000){certLast=["r"];return 1;}
 let usage=m*d;for(let i=0;i<k;i++)usage+=w0(L[i]);
 scoreSeen=Math.max(scoreSeen,usage);
 if(usage>TURN){certLast=["w"];return 2;}
 for(let i=0;i<N;i++){
   rev[i*N+i]=M[i*N+i]=finePair(L,H,i,i);
   for(let j=i+1;j<N;j++){
      const w=M[i*N+j]=finePair(L,H,i,j);
      if(w>TURN/2){certLast=["p",i,j];return 3;}
   }
 }

 if(k===7 && m===7 && process.env.FIVE_PROJ) {
   const O=k, K=6;
   const cap0=TURN-6*d;
   const side=Array.from({length:k},(_,i)=>M[i*N+O]);
   const base=side.map(x=>Math.max(d,2*x));
   const pair=(i,j)=>side[i]+side[j]+M[Math.min(i,j)*N+Math.max(i,j)];
   const E=(i,j)=>Math.max(0,pair(i,j)-base[i]-base[j]);
   const M0=[];
   for (let i=0;i<K;i++) if(pair(i,K)>cap0)M0.push(i);
   for(let a=0;a<M0.length;a++)for(let b=a+1;b<M0.length;b++)for(let c=b+1;c<M0.length;c++)for(let e=c+1;e<M0.length;e++){
     const I=[M0[a],M0[b],M0[c],M0[e]];
     const comb = I.flatMap((i,f)=>I.slice(f+1).map(j=>pair(i,j)));
     const twoCondition = Math.min(...comb)+2*side[K]+4*d;
     if(twoCondition>TURN){certLast=["U",...I,K];return 12;}
     if (!I.every((i,f)=>I.every((j,g)=>f>=g||pair(i,j)>cap0)))continue;
     const S=[...I,K], C0=2*d+S.reduce((s,x)=>s+base[x],0), slack=TURN-C0;
     let minE=TURN;
     for(let f=0;f<4;f++)for(let g=f+1;g<4;g++)minE=Math.min(minE,E(I[f],I[g]));
     if(minE>slack){certLast=["J",...S];return 12;}
     if(process.env.FIVE_PROJ==="simple")continue;
     const D=S.map(i=>S.map(j=>i===j?0:E(i,j)));
     function hasTwoRuns(p,mask){
       if(mask===31){
         const w=[D[p[0]][p[1]],D[p[1]][p[2]],D[p[2]][p[3]],D[p[3]][p[4]]];
         for(let gap=0;gap<4;gap++){
          const x=w.map((v,f)=>f===gap?0:v);
          if(Math.max(...x,x[0]+x[2],x[0]+x[3],x[1]+x[3])<=slack)return true;
         }
         return false;
       }
       for(let j=0;j<5;j++)if(!(mask&(1<<j)))if(hasTwoRuns([...p,j],mask|(1<<j)))return true;
       return false;
     }
     if(!hasTwoRuns([],0)){certLast=["K",...S];return 12;}
   }
 }
 for(let width=1;width<N;width++)for(let i=0;i+width<N;i++){
  const j=i+width,z=i*N+j;
  rev[z]=2*M[z]+(width===1?0:rev[z+N-1]);
  scoreSeen=Math.max(scoreSeen,rev[z]);
  if(rev[z]>TURN){certLast=["v",i,j];return 4;}
  if(width===1)cyc[z]=2*M[z];
  else if(width===2)cyc[z]=M[z]+M[z-1]+M[z+N];
  else cyc[z]=cyc[z+N-1]+M[z]+M[z-1]+M[z+N]-M[z+N-1];
  if(H[j]-L[i]<2000){
   scoreSeen=Math.max(scoreSeen,cyc[z]);
   if(cyc[z]>TURN){certLast=["c",i,j];return 5;}
  }
 }

 if (process.env.FULL_SUBSETS) {
   const RQ=new Int32Array(N*N),CQ=new Int32Array(N*N);
   for(let i=0;i<N;i++)RQ[i*N+i]=M[i*N+i];
   for(let width=1;width<N;width++)for(let a=0;a+width<N;a++){
    const b=a+width,x=a*N+b;
    let high=Math.max(RQ[x+N],RQ[x-1],2*M[x]+(width===1?0:RQ[x+N-1]));
    RQ[x]=high;
    if(high>TURN){certLast=["V",a,b];return 8;}
    let E=M[x];
    for(let c=a+1;c<b;c++){
     E=Math.max(E,M[a*N+c]+M[c*N+b]);
     for(let e=c+1;e<b;e++)E=Math.max(E,CQ[c*N+e]+M[a*N+e]+M[c*N+b]);
    }
    CQ[x]=E;
    if(H[b]-L[a]<2000&&E+M[x]>TURN){certLast=["C",a,b];return 9;}
   }
 }
  for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let l=j+1;l<N;l++){
   if(M[i*N+j]+M[j*N+l]+M[i*N+l]>TURN){certLast=["t",i,j,l];return 6;}
 }
 return -1;
}
function rec(L,H,dep){
 if(terminal){if(residual===null)pending.push([[...L],[...H],dep]);return;}
 if(nodes>=budget||ngNodes>=maxAng||Date.now()-begin>runtimeCap){complete=false;terminal=true;pending.push([[...L],[...H],dep]);return;}
 nodes++;
 let rej=trim(L,H);
 if(rej>=0){count[rej]++;
  if(certLast===null)throw Error("missing witness");return certLast; }
 let idx=-1,maxw=0, sum=0;
 for(let i=0;i<k;i++){const j=plain?i:k-i-1,w=H[j]-L[j];sum+=w;if(w>maxw){maxw=w;idx=j;}}


 const wide=+(process.env.WIDE||0);
 let orderHint=null;
 if(maxw>refThreshold&&maxw<=wide&&(dep%2===0||maxw>=180)){
   const ans=certifyOrder(L,H,acMode,!!process.env.CONTACT,process.env.CONTACT?6:0);
   wcalls++; wstates+=ans.stateNodes;
   if(!ans.answer){count[7]++; wcut++; return ["W"];}
   if(ans.witness)orderHint=ans.witness[0];
 }

 if(maxw<=refThreshold){
   if(process.env.GAP_DP){
     const z=gapClosure(L,H);
     testG++; sumF+=z.fullFail||0;sumWin+=z.windowFail||0;sumAdj+=z.adjFail||0;sumTriple+=z.tripleFail||0;
     if(z.kind==="DP"||z.kind==="GAP-X"||z.kind==="HALL"||z.kind==="HALL-base"){count[z.kind==="DP"?10:z.kind==="GAP-X"?11:12]++;return ["H"];}
     if(process.env.GAP_DP==="only"){
       if(maxw<=1){residual={L:[...L],H:[...H],result:z};complete=false;terminal=true;return;}
     }
   }
   if(process.env.GAP_DP!=="only"){
   const a=certifyOrder(L,H,acMode,!!process.env.CONTACT,process.env.CONTACT?6:0);ng++;ngNodes+=a.stateNodes;
   if(!a.answer){count[7]++;return process.env.COUNT_ONLY?["g"]:preserveAngular(L,H);}
   if(a.stateNodes>graphBudget){cap++;}
   if(maxw<=1){
      residual={L:[...L],H:[...H],result:a};complete=false;terminal=true;return;
   }
   }
 }
 if(idx<0||maxw<=1){residual={L:[...L],H:[...H]};complete=false;terminal=true;return;}
 const chooseMid=(i)=>{let mid=(L[i]+H[i])>>1;
   if(H[i]-L[i]>stride&&mid>=stride){
     const q=Math.round(mid/stride)*stride;
     if(q>L[i]&&q<H[i])mid=q;
   }return mid;
 };
 let mid=chooseMid(idx);
 if(maxw>60&&dep%2===0){
   let best=-Infinity;
   const choices=Array.from({length:k},(_,i)=>i).filter(i=>H[i]-L[i]>=Math.max(35,maxw*.30));
   for(const ix of choices){
     const pr=chooseMid(ix);
     const H1=H.slice(); H1[ix]=pr;
     const L1=L.slice(); L1[ix]=pr;
     const o=trim(L.slice(),H1),a=scoreSeen; trialCalls++;
     const y=trim(L1,H.slice()),b=scoreSeen; trialCalls++;
     const br=(o>=0?1:0)+(y>=0?1:0);
     const gg=(o<0?guidedScore(L,H1,orderHint):0)+(y<0?guidedScore(L1,H,orderHint):0);
     const score=br*1e7+(o>=0?1e6:a)+(y>=0?1e6:b)+Math.min(o>=0?1e6:a,y>=0?1e6:b)+(H[ix]-L[ix])*2+gg;
     if(score>best){idx=ix;mid=pr;best=score;}
   }
 }
 const L0=L.slice(),H1=H.slice();L0[idx]=mid;H1[idx]=mid;
 if(nodes-stamp>10000){console.log("PROGRESS",JSON.stringify({m,nodes,ng,ngNodes,cap,testG,elapsed:Date.now()-begin}));stamp=nodes;}
 const right=rec(L0,H.slice(),dep+1);const left=rec(L,H1,dep+1);return ["s",idx,mid,left,right];
}
const minR=hasOrigin?2*QX:(order===7?2304:QX);
const l=Int32Array.from({length:N},(_,i)=>i>=k?V:minR);
const h=Int32Array.from({length:N},(_,i)=>i>=k?V:J);

l[0]=Math.max(l[0],low0);h[0]=high0;
if(k===7&&process.env.NARROW7){l[6]=3280;h[6]=3796;}
const initial=process.argv[16]?JSON.parse(process.argv[16]):[[[...l],[...h],0]];
const tree=initial.map(([a,b,dep])=>rec(Int32Array.from(a),Int32Array.from(b),dep));

console.log(JSON.stringify({order,V,J,m,k,complete,nodes,ng,ngNodes,cap,testG,sumF,sumWin,sumAdj,sumTriple,lowerSteps,upperSteps,assignments,trialCalls,certGraphStates,certMax,graphCertRows,count:[...count],residual,wcalls,wstates,wcut,gClosed,elapsed:Date.now()-begin,angleQueries:cacheAngle.size}));
if(pending.length)console.log('PENDING',JSON.stringify(pending));
if(!complete)process.exitCode=2;

return {complete,nodes,cap,ng,ngNodes,testG,counts:[...count],wcalls,wstates,wcut,gClosed,residual,pending_n:pending.length,ms:Date.now()-begin};