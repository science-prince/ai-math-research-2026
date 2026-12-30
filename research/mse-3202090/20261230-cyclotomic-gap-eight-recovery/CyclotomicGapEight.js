"use strict";
// Exact search of the 24-grid for cofactor gap k=8, via integer q bisection.
const N=8,D=32768n,Q=238448270253n,U=1378935720697n,KT=10n**16n,E=100000n;
const B=[1n,2n,10n,64n,462n,3584n,29172n,245760n,2124694n];
const signs=[1n,-1n], cuts=[1,3,5,7], pow4=j=>4n**BigInt(j),cube=x=>x*x*x;
const cd=(a,b)=>(a+b-1n)/b;
function ok(c){if(!c)throw Error("exact invariant");}
function troot(y){let l=0n,h=1n;while(cube(h)<=y)h*=2n;while(h-l>1n){let x=(h+l)/2n;if(cube(x)<=y)l=x;else h=x}ok(cube(l)<=y&&y<cube(l+1n));return l;}
function residues(C,s){
 return C.map((_,i)=>{
   const v=D*B.slice(0,i+1).reduce((a,b,j)=>a+s**BigInt(j+1)*b*pow4(i-j)*C[i-j],0n);
   ok(v%pow4(i)===0n);return v/pow4(i);
 });
}
function inter(q,a,h,b){
 const tl=troot(q*cube(KT)),tr=tl+1n,base=h+b*q;
 const divlo=a===1n?tr:tl,divhi=a===1n?tl:tr;
 const common=KT*KT;
 const lb=D*(tl*tl*divlo+a*KT*common)-base*common*divlo;
 const ub=D*(tr*tr*divhi+a*KT*common)-base*common*divhi;
 return [lb*E>common*divlo,ub*E< -common*divhi];
}
function recovery(a,h,b){
 let lo=cd(cube(D*50000n),cube(b*50000n+1n)),hi=cube(D*50000n)/cube(b*50000n-1n);
 if(lo<=Q)lo=Q+1n;if(hi>U)hi=U;if(lo>hi)return null;
 let L=cd(lo-1n,24n),H=(hi-1n)/24n;
 while(L<=H){
  const i=(L+H)/2n,q=24n*i+1n,[more,less]=inter(q,a,h,b);
  ok(!(more&&less));
  if(more)L=i+1n;else if(less)H=i-1n;else return q;
 }
 return null;
}
let patterns=0,trials=0,hits=0;
for(let idx=0;idx<81;idx++){
 let v=idx,p=Array(N+1).fill(0n),a=0n;p[0]=1n;
 for(const d of cuts){
  let e=v%3-1;v=Math.floor(v/3);
  if(d===1)a=BigInt(-e);
  if(e===1){for(let i=N;i>=d;i--)p[i]-=p[i-d];}
  if(e===-1){for(let i=d;i<=N;i++)p[i]+=p[i-d];}
 }
 for(const s of signs){
  patterns++;
  const H=residues(p,s);
  for(const b of [3n,4n,5n]){
   trials++;
   const q=recovery(a,H[N],b);
   if(q!==null){hits++;console.log("POSSIBLE",idx,String(s),String(b),String(q));}
  }
 }
}
ok(patterns===162&&trials===486&&hits===0);
console.log("patterns",patterns,"trials",trials,"q_grid_hits",hits);
