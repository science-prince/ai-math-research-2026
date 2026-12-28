"use strict";

function C(n,k){if(k<0||k>n)return 0n;k=Math.min(k,n-k);let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a;}
function pop(x){let r=0;for(x>>>=0;x;x=(x&(x-1))>>>0)r++;return r;}
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
function setup(k){
 const V=2**k,Q=3**k,all=(2**V-1)>>>0;
 const masks=new Uint32Array(Q),tops=new Uint8Array(Q),par=[];
 for(let q=0;q<Q;q++){
  let steps=q;const list=[],p=[];let top=0;
  for(let j=0;j<k;j++){
   const u=steps%3;steps=Math.floor(steps/3);list.push(u);
   if(u!==0)top++;
   if(u!==2)p.push(q+(2-u)*3**j);
  }
  let m=0;
  for(let v=0;v<V;v++)if(list.every((u,j)=>u===2||u===((v>>j)&1)))m|=(1<<v);
  masks[q]=m>>>0;tops[q]=top;par.push(p);
 }
 const exact=new Uint8Array(k+1), J=new Uint8Array(Q);
 function vector(f){
  exact.fill(0);
  for(let q=0;q<Q;q++)J[q]=+((((f&masks[q])>>>0)===masks[q]));
  for(let q=0;q<Q;q++)if(J[q]){
   let own=true;
   for(const p of par[q])if(J[p]){own=false;break;}
   if(own)exact[tops[q]]++;
  }
  return exact;
 }
 const up=[],cmp=[],inc=[];
 for(let x=0;x<V;x++){
  let hi=0,co=0,plus=0;
  for(let y=0;y<V;y++){
   if((x&y)===x)hi|=1<<y;
   if((x&y)===x||(x&y)===y)co|=1<<y;
  }
  for(let j=0;j<k;j++)if(!(x&(1<<j)))plus|=1<<(x|(1<<j));
  up.push(hi>>>0);cmp.push(co>>>0);inc.push(plus>>>0);
 }
 return {V,Q,all,vector,up,cmp,inc};
}
function verify(k,n,checkEveryTruth){
 const S=setup(k), M=Number(C(k,Math.floor(k/2))), r=Math.ceil(k/2);
 const j0=Math.max(0,r-1), den=[], weight=[];
 let D=1n;for(let j=j0;j<k;j++){den[j]=C(n-j,k-j);D=D/gcd(D,den[j])*den[j];}
 let conserv=0n;for(let j=j0;j<k;j++){weight[j]=D/den[j];conserv+=C(k,j)*C(j,Math.floor(j/2))*weight[j];}
 const min=Math.max(0,M-Number((conserv+D-1n)/D)+1);
 let cases=0,keysCovered=0,keysAll=0,worst=-1000000000n,fixture=null,closed=0;
 const vect=new Map();
 function inspect(f,kt=-1){
  const pv=S.vector(f), top=pv[k];
  if(kt>=0&&kt!==top)throw Error("key verification failed");
  if(top>M)throw Error("top could exceed Sperner bound");
  let left=0n;for(let j=j0;j<k;j++)left+=BigInt(pv[j])*weight[j];
  const gap=left-BigInt(M-top)*D;
  if(gap>0n)throw Error("weighted deficit false K="+k+" n="+n+" f="+f+" q="+top+" gap="+gap);
  if(top===M){if(left)throw Error("saturated with leftovers");closed++;}
  if(top===M&&left===0n&&gap===0n){}else if(gap>worst){worst=gap;fixture=f>>>0;}
  const label=Array.from(pv).join(",");vect.set(label,(vect.get(label)??0)+1);
  cases++;
 }
 if(checkEveryTruth){
  for(let f=0;f<2**S.V;f++)inspect(f);
 }else{
  function dfs(can,chosen,q,U){
   keysAll++;
   if(q>=min){
    keysCovered++;
    const outside=(S.all^U)>>>0;
    let banned=0,avail=outside;
    while(avail){
     const l=(avail&-avail)>>>0,x=31-Math.clz32(l);avail=(avail^l)>>>0;
     if((S.inc[x]&outside)===0)banned|=l;
    }
    const free=(outside&~banned)>>>0;
    for(let sub=free;;sub=((sub-1)&free)>>>0){
     inspect((U|sub)>>>0,q);
     if(!sub)break;
    }
   }
   while(can){
    const l=(can&-can)>>>0,x=31-Math.clz32(l);
    can=(can^l)>>>0;
    dfs((can&~S.cmp[x])>>>0,(chosen|l)>>>0,q+1,(U|S.up[x])>>>0);
   }
  }
  dfs(S.all,0,0,0);
 }
 console.log("LOCAL_K",k,"N_MIN",n,"ALL_TRUTH",checkEveryTruth,"ANTICHAINS",keysAll,"INSPECTED_ANTICHAINS",keysCovered,
   "MIN_TOP_PRUNING",min,"EXACT_TRUTH_CONFIGS",cases,"SATURATED",closed,"PROFILE_VECTORS",vect.size,
   "SCALE",D.toString(),"CONSERVATIVE_BOUND_NUM",conserv.toString(),
   "NONSAT_BEST_SLACK_NUM",worst.toString(),"EXAMPLE",fixture===null?null:fixture.toString(16));
}
for(const [k,n] of [[1,1],[2,2],[3,5],[4,9]])verify(k,n,true);
verify(5,16,false);
