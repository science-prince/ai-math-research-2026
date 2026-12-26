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



function gapClosure(L,H) {
 const A=Array.from({length:k+1},(_,i)=>Array.from({length:k+1},(_,j)=>
  i===k&&j===k?d:finePair(L,H,Math.min(i,j),Math.max(i,j))));
 const O=k;const top=(1<<k)-1;const cap=TURN-(m-1)*d;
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
 const dps=Array.from({length:m+1},()=>Array(1<<k).fill(15000000));dps[0][0]=0;
 for(let g=1;g<=m;g++)for(let mask=0;mask<=top;mask++){
  for(let v=mask;;v=(v-1)&mask){
   dps[g][mask]=Math.min(dps[g][mask],dps[g-1][mask^v]+min[v]);
   if(v===0)break;
  }
 }
 if(dps[m][top]>TURN)return {kind:"DP",base:dps[m][top],visits,groupings:0,tours:0};
 let groupings=0,tours=0,adjFail=0,tripleFail=0,search=0, maxSlack=0;
 let residual=null;
 function outer(used,B,total){
  search++;
  const remaining=used^top;
  if(total+dps[m-B.length][remaining]>TURN)return true;
  if(!remaining){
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
     tours++;
     residual={P,C,slack,u:u+mat[a][f],v:v+x+y};
     return false;
    }
    const a=P[P.length-1],b=P[P.length-2];
    const seen=new Set();
    for(let j=1;j<m;j++)if(!(S&(1<<j))){
     const name=C[j][0].join(",");if(seen.has(name))continue;seen.add(name);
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
  for(let v=remaining;v;v=(v-1)&remaining)if(v&bit){
    if(total+min[v]+dps[m-B.length-1][remaining^v]>TURN)continue;
    for(const x of opts[v])if(!outer(used|v,B.concat([x]),total+x[1]))return false;
  }
  return true;
 }
 const closed=outer(0,[],0);
 return {kind:closed?"GAP-X":"open",base:dps[m][top],visits,groupings,tours,adjFail,tripleFail,search,maxSlack,residual};
}

const L=[1300,1754,3180,3180,3180,3187,3768,5013,5013,5013,5013,5013,5013,5013];
const H=[1301,1755,3181,3181,3181,3188,3769,5013,5013,5013,5013,5013,5013,5013];
console.log(JSON.stringify(gapClosure(L,H)));
if(process.argv[16]){
 const z=require("node:zlib");const D=JSON.parse(z.gunzipSync(Buffer.from(process.argv[16],"base64")));
 const C={},arr=[];let tsum=0;
 for(const r of D){const start=Date.now();const res=gapClosure(r.Lo,r.Hi);C[res.kind]=(C[res.kind]||0)+1;arr.push({k:res.kind,mx:res.maxSlack,n:res.search,groups:res.groupings});tsum+=Date.now()-start;}
 console.log(JSON.stringify({counts:C,maxSearch:Math.max(...arr.map(a=>a.n||0)),ms:tsum,sample:arr.length}));
}