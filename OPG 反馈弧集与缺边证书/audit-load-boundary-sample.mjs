// Reproduce with Node >=18: node audit-load-boundary-sample.mjs
const result=(()=>{
"use strict";
const pc=x=>{let z=0;for(;x;x&=x-1)z++;return z;};
const bit=x=>31-Math.clz32(x);
function circ(n,D){return [...Array(n)].map((_,v)=>D.reduce((a,d)=>a|(1<<((v+d)%n)),0));}
function ins(A){const n=A.length;return A.map((_,v)=>A.reduce((m,a,i)=>m|((a>>v&1)<<i),0));}
function pre(A,cut=true){
 const n=A.length,N=(1<<n)-1,B=ins(A);let diag=false,D=0,R=0;
 for(let i=0;i<n;i++){
  if((A[i]>>i&1)||(A[i]&B[i]))return {why:"loop/digon"};
  for(let j=i+1;j<n;j++){
   if((A[i]>>j&1)&&(A[j]&B[i]))return {why:"triangle"};
   if((A[j]>>i&1)&&(A[i]&B[j]))return {why:"triangle"};
   if(((A[i]|B[i])>>j&1)&&!((A[i]|B[i])&(A[j]|B[j])))return {why:"commonNeighbor"};
   if((A[i]|B[i])>>j&1)continue;
   const p=pc(A[i]&B[j]),q=pc(A[j]&B[i]);
   D+=Number(p>0)+Number(q>0);
   if(p>0)R+=q;if(q>0)R+=p;
   if(p>=2&&q>=2)diag=true;
  }
 }
 if(!(D<R))return {why:"return",D,R};
 if(!diag)return {why:"diag",D,R};
 let margin=Infinity;
 if(cut)for(let S=1;S<1<<(n-1);S++){
   const T=N^S;let p=0,q=0;
   for(let s=S;s;){const b=s&-s;s^=b;const v=bit(b);p+=pc(A[v]&T);q+=pc(B[v]&T);}
   const Z=pc(S)*pc(T)-p-q, m=2*Math.min(p,q)-Z;
   margin=Math.min(margin,m);if(m<=0)return {why:"cut",D,R,S,margin};
 }
 return {ok:true,D,R,margin};
}
function minorder(A){
 const n=A.length,N=1<<n,dp=new Uint16Array(N),choices=new Uint32Array(N);
 for(let S=1;S<N;S++){
  let m=65535,c=0;
  for(let K=S;K;){const b=K&-K;K^=b;const v=bit(b),t=dp[S^b]+pc(A[v]&(S^b));if(t<m){m=t;c=b;}else if(t===m)c|=b;}
  dp[S]=m;choices[S]=c;
 }
 function* orders(S=N-1,tmp=[]){
   if(!S){yield [...tmp].reverse();return;}
   for(let K=choices[S];K;){const b=K&-K;K^=b;tmp.push(bit(b));yield* orders(S^b,tmp);tmp.pop();}
 }
 let count=new Array(N);count[0]=1n;
 for(let S=1;S<N;S++){let c=0n;for(let K=choices[S];K;){const b=K&-K;K^=b;c+=count[S^b];}count[S]=c;}
 return {beta:dp[N-1],count:count[N-1],orders};
}
function wit(A,order){
 const n=A.length,W=[],E=[];
 for(let x=0;x<n;x++)for(let y=x+1;y<n;y++){
   const i=order[x],j=order[y];
   if(!(A[j]>>i&1))continue;
   const w=[];W.push(w);E.push([i,j]);
   for(let v=x+1;v<y;v++){
     const k=order[v];
     if((A[k]>>j&1)&&!(A[k]>>i&1))w.push(i*n+k);
     if((A[i]>>k&1)&&!(A[j]>>k&1))w.push(k*n+j);
   }
 }
 return {W,E};
}
function match(W,n){
 const M=new Int32Array(n*n).fill(-1);
 function dfs(e,vis){
  for(const p of W[e>>1])if(!vis[p]){vis[p]=1;if(M[p]===-1||dfs(M[p],vis)){M[p]=e;return true;}}
  return false;
 }
 let a=0;
 for(let e=0;e<2*W.length;e++)if(dfs(e,new Uint8Array(n*n)))a++;
 return a;
}
function fit(W){
 const b=W.length,K=W.reduce((s,w)=>s+w.length,0),source=0,sink=1;
 const R=[...new Set(W.flat())].sort((a,b)=>a-b),id=new Map(R.map((p,i)=>[p,2+b+i]));
 if(W.some(w=>w.length<2))throw Error("not a min order's witnesses");
 if(!b)return {ok:true};
 const n=2+b+R.length,G=Array.from({length:n},()=>[]),C=4*K*K+1,deg=new Map();
 function arc(i,j,c,x){const a={j,c,x,back:G[j].length};G[i].push(a);G[j].push({j:i,c:-c,x:0,back:G[i].length-1});return a;}
 const forced=[];
 for(let e=0;e<b;e++){
   forced.push(arc(source,2+e,-C,2));arc(source,2+e,0,W[e].length-2);
   for(const p of W[e]){arc(2+e,id.get(p),0,1);deg.set(p,(deg.get(p)||0)+1);}
 }
 for(const p of R)for(let j=0;j<deg.get(p);j++)arc(id.get(p),sink,2*j,1);
 let sum=0,best=null,stats=[];
 for(let S=1;S<=K;S++){
   const D=new Float64Array(n).fill(Infinity),PV=new Int32Array(n).fill(-1),PE=new Int32Array(n).fill(-1);
   D[source]=0;
   for(let i=0;i<n-1;i++){
     let delta=false;
     for(let v=0;v<n;v++)if(Number.isFinite(D[v]))for(let j=0;j<G[v].length;j++){
       const a=G[v][j], z=D[v]+a.c;if(a.x&&z<D[a.j]){D[a.j]=z;PV[a.j]=v;PE[a.j]=j;delta=true;}
     }
     if(!delta)break;
   }
   if(!Number.isFinite(D[sink]))throw Error("flow stuck");
   for(let v=sink;v!==source;v=PV[v]){const a=G[PV[v]][PE[v]];a.x--;G[v][a.back].x++;}
   sum+=D[sink];
   if(S>=2*b){
     if(forced.some(a=>a.x))throw Error("mandatory source not filled");
     const P=sum+2*b*C, gap=(S-2*b)*S-2*b*P;
     stats.push([S,P,gap]);
     if(!best||gap>best.gap)best={S,P,gap};
     if(gap>=0)return {ok:true,best,stats};
   }
 }
 return {ok:false,best,stats};
}
function analyze(A,limit=10000){
 const pf=pre(A);if(!pf.ok)return pf;
 const m=minorder(A),n=A.length,beta=m.beta;let nSeen=0,hall=0,best=null,obstruction=null;
 for(const O of m.orders()){
   const W=wit(A,O).W, a=match(W,n);nSeen++;
   if(a===2*beta){hall++;return {...pf,ok:"hall",beta,order:O,nSeen,minOrders:m.count.toString(),minW:Math.min(...W.map(w=>w.length))};}
   const f=fit(W);if(f.ok)return {...pf,ok:"flow",beta,order:O,nSeen,minOrders:m.count.toString(),w:W,f:b64(f)};
   if(!best||f.best.gap>best.gap){best=f.best;obstruction={O,W,stats:f.stats};}
   if(nSeen>=limit)break;
 }
 return {...pf,ok:false,beta,nSeen,minOrders:m.count.toString(),exhaustive:BigInt(nSeen)===m.count,best,obstruction};
}
function b64(f){return [f.best,f.stats];}


const F=[2,12,32,16,64,65,2], O=[0,1,2,3,4,5,6];
const v=wit(F,O),optF=minorder(F),deg=Object.fromEntries([...new Set(v.W.flat())].map(p=>[p,v.W.filter(w=>w.includes(p)).length]));
const exact={F,O,W:v.W,E:v.E,loads:v.W.map(w=>w.reduce((a,p)=>a+1/deg[p],0)),min:optF.beta,minOrders:String(optF.count),hall:match(v.W,7),fit:fit(v.W)};
let seed=60238425;
function R(k){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%k;}
const rr=[];let partial=null,all=null,attempt=0;
for(let n=5;n<=10&&!all;n++)for(let model=0;model<=1&&!all;model++){
 let beta2=0,fail=0;
 for(let t=0;t<2000;t++){
   attempt++;const A=Array(n).fill(0),I=Array(n).fill(0),E=[];
   for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
    if(model||((i<Math.floor(n/2))!==(j<Math.floor(n/2))))E.push([i,j]);
   for(let i=E.length-1;i>0;i--){const j=R(i+1);[E[i],E[j]]=[E[j],E[i]];}
   const density=65+R(36);
   for(let [i,j] of E)if(R(100)<density){
    if(R(2))[i,j]=[j,i];
    if(A[j]&I[i]){[i,j]=[j,i];if(A[j]&I[i])continue;}
    A[i]|=1<<j;I[j]|=1<<i;
   }
   const op=minorder(A);if(op.beta<2)continue;beta2++;
   let first=null,good=false,count=0;
   for(const Q of op.orders()){
    const z=wit(A,Q),h=match(z.W,n);count++;
    if(h===2*op.beta){good=true;break;}
    if(!first)first={Q,z,h};
   }
   if(first){fail++;if(!partial)partial={n,A,model,beta:op.beta,minOrders:String(op.count),first,flow:fit(first.z.W)};}
   if(!good){all={n,A,model,beta:op.beta,minOrders:String(op.count),first,flow:fit(first.z.W)};break;}
 }
 rr.push({n,model,beta2,fail});
}
return {exact,rr,partial,all,attempt};

})();
console.log(JSON.stringify(result));
