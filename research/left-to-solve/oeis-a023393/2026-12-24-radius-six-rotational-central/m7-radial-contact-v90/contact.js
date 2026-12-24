
const process={env:{GRAPH_BUDGET:750}};
const order=2,QX=1000,V=5013,J=4216,N=14,k=7,m=7,S=1000000,TURN=S,circ=S,cacheAngle=new Map();
const direct=false;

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

return {fineAngle,fineUpper,finePair,certifyOrder,contactCheck,arcUpper,angleSilhouette,d};
