
const fs=require('fs');
const N=28,B=20,U=100,S=1e6,TURN=2*S, LEN=U+1;
const rawTable=fs.readFileSync(process.argv[2]||"T.txt");
const crypto=require("node:crypto");
if(crypto.createHash("sha256").update(rawTable).digest("hex")!=="af84c6ba29ee7f429630c2d1fc55f0c512e908552138455e85a03b403d4b4808")throw Error("changed certified angle table");
const T=Int32Array.from(rawTable.toString("utf8").match(/\d+/g),Number);
const d=T[U*LEN+U];
const k=13,m=15;
const table=(x,y)=>T[x*LEN+y];
const circ=2e6;
const graphBudget=1000000;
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

function certifyOrder(L,H,mode) {
 W=new Int32Array(N*N);
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
   const w=Math.min(table(L[i],H[j]),table(Math.min(H[i],H[j]),H[j]));
   W[i*N+j]=W[j*N+i]=w;
 }

 minA=Int32Array.from({length:k},(_,i)=>Math.min(table(L[i],U),table(H[i],U)));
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
 if(D===null)return {answer:false,stateNodes:0};
 seeds.splice(1,0,anchor);
 const remain=Array.from({length:k-1},(_,i)=>k-2-i);
 const type=(n)=>L[n]*N*10+H[n];
 const used={};
 let witness=null;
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
     let lower=dup[typ]===undefined?1:P.indexOf(dup[typ])+1;
     const upper=n;
     const C=findpos(X,P,ix,lower,upper);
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


const assert=require("node:assert/strict");
const fixtures=[
  [[26,27,30,45,61,62,63,63,63,63,63,63,70],[27,28,32,47,63,63,64,64,64,64,64,64,72]],
  [[26,27,28,39,59,62,63,63,63,63,64,64,67],[27,28,30,41,61,63,64,64,64,64,65,65,69]],
  [[26,28,30,42,60,60,62,63,63,63,63,64,69],[27,29,32,44,62,61,63,64,64,64,64,65,71]],
  [[25,27,27,38,60,60,61,61,61,61,62,63,70],[26,28,29,40,62,61,62,62,62,62,63,64,72]]
];
for (const [L,H] of fixtures){
  let l=L.concat(Array(15).fill(99)),h=H.concat(Array(15).fill(100));
  const ac=certifyOrder(l,h,3), baseline=certifyOrder(l,h,1);
  assert.equal(ac.answer,false);
  assert.equal(baseline.answer,false);
  console.log(JSON.stringify({L,H,acNodes:ac.stateNodes,plainNodes:baseline.stateNodes}));
}
