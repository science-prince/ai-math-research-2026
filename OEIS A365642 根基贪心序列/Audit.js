// Exact finite audit of OEIS A365642; no external algorithms or dependencies.
const ck=(b,s)=>{if(!b)throw Error(s)};
const gd=(x,y)=>{while(y){const a=x%y;x=y;y=a}return x};
function sieve(M){
 const p=[],spf=new Int32Array(M+1), rad=new Uint32Array(M+1);rad[1]=1;
 for(let n=2;n<=M;n++){
   if(!spf[n]){p.push(n);for(let j=n;j<=M;j+=n)if(!spf[j])spf[j]=n}
   const h=spf[n],v=n/h;rad[n]=(v%h===0?1:h)*rad[v];
 }
 return {p,rad};
}
function factors(N,ps){
 const P=[];let x=N;
 for(const a of ps){
   const p=BigInt(a);
   if(p*p>x){if(x>1n)P.push(x);return P}
   if(x%p===0n){P.push(p);do{x/=p}while(x%p===0n)}
 }
 return x===1n?P:null; // Do not assume a large unchecked residual is prime.
}
function knownPowerBound(P,seen){
 let top=null;
 for(const p of P){let q=p;while(seen.has(q))q*=p;if(top===null||q<top)top=q}
 return top;
}
function minimumByExponentLedger(P,seen){
 let best=knownPowerBound(P,seen);
 function visit(i,x){
   if(i===P.length){if(x<best&&!seen.has(x))best=x;return}
   const p=P[i];while(x<best){visit(i+1,x);x*=p}
 }
 visit(0,1n);return best;
}
class Heap{
 constructor(){this.h=[]}
 push(z){const h=this.h;let i=h.length;h.push(z);while(i>0){const j=(i-1)>>1;if(h[j][0]<=z[0])break;h[i]=h[j];i=j}h[i]=z}
 pop(){const h=this.h,top=h[0],z=h.pop();let i=0;if(!h.length)return top;while(i*2+1<h.length){let j=i*2+1;if(j+1<h.length&&h[j+1][0]<h[j][0])j++;if(h[j][0]>=z[0])break;h[i]=h[j];i=j}h[i]=z;return top}
}
function minimumByOrderedHeap(P,seen){
 const q=new Heap;q.push([1n,0]);
 while(q.h.length){
   const [x,i]=q.pop();if(!seen.has(x))return x;
   for(let j=i;j<P.length;j++)q.push([x*P[j],j]);
 }
 throw Error("empty eligible monoid");
}
function run(target=2000){
 const {p,rad}=sieve(200000),N=rad.length-1,title=[1n,2n],seen=new Set(title),
       pure=new Map([[2n,[[2n,2]]]]),support=new Map([["",1n],["2",2n]]), tag=[[],[2n]], eligible=[0,0];
 let max=2n,maxSum=0n,stop=null,head=3,scans=0,overs=0;
 for(let n=3;n<=target;n++){
   const q=title.at(-1)+title.at(-2),P=factors(q,p);if(!P){stop={update:n,unfactoredSum:q.toString()};break}
   if(q>maxSum)maxSum=q;ck(P.length>0&&P.every(d=>q%d===0n),"bad distinct sum factors");
   let rem=q;for(const d of P)while(rem%d===0n)rem/=d;ck(rem===1n,"factor ledger did not exhaust sum");
   const a=minimumByExponentLedger(P,seen), b=minimumByOrderedHeap(P,seen);
   ck(a===b&&!seen.has(a)&&a>0n,"independent greedy methods disagree");
   if(a<=BigInt(N)){
     let k=head;while(seen.has(BigInt(k))||q%BigInt(rad[k])!==0n)k++;
     ck(BigInt(k)===a,"radical direct scan disagrees");scans++;
   }
   if(a>q){ck(seen.has(q),"overshoot without reused sum");overs++}
   let rest=a;const U=[];
   for(const d of P)if(rest%d===0n){U.push(d);while(rest%d===0n)rest/=d}
   ck(rest===1n,"selected support not covered");
   const sk=U.join(",");ck(!support.has(sk)||support.get(sk)<a,"support order violation");support.set(sk,a);
   if(U.length===1){const h=U[0];if(!pure.has(h))pure.set(h,[]);const L=pure.get(h);
     ck((!L.length?h:h*L.at(-1)[0])===a,"skipped a pure power");L.push([a,n]);}
   ck(gd(title.at(-2),title.at(-1))===1n&&gd(title.at(-1),a)===1n&&gd(title.at(-2),a)===1n,"consecutive triple not coprime");
   title.push(a);tag.push(U);seen.add(a);while(seen.has(BigInt(head)))head++;if(a>max)max=a;
   eligible.push(q);
 }
 let tr={tested:0,hasOvershoot:0,hasLargeMixed:0,hasThreeLargeBases:0,ordinaryAndPureWindow:0}, maxEvenGap=0, last=0;
 for(let n=3;n<=title.length;n++){
   if(eligible[n-1]%2n===0n){if(last)maxEvenGap=Math.max(maxEvenGap,n-last);last=n;}
   if(n>=5&&title[n-1]>4n){
     const X=title[n-1],w=title.slice(n-5,n),u=tag.slice(n-5,n),o=title.slice(n-3,n).some((a,i)=>a>eligible[n-3+i]),
       m=w.some((a,i)=>4n*a>=X&&u[i].length>=2),
       S=new Set(w.flatMap((a,i)=>4n*a>=X&&u[i].length===1?[u[i][0]]:[]));
     ck(o||m||S.size>=3,"five-window trichotomy failed");
     tr.tested++;tr.hasOvershoot+=+o;tr.hasLargeMixed+=+m;tr.hasThreeLargeBases+=+(S.size>=3);
     if(!o&&!m)tr.ordinaryAndPureWindow++;
   }
 }
 const two=pure.get(2n),three=pure.get(3n), witnessRanges=[];
 for(let i=0;i+1<two.length;i++){
   const [X,n]=two[i], [Y,m]=two[i+1];ck(X%3n!==Y%3n,"powers two do not alternate mod3");
   if(m+1>title.length)break;
   const R=[];
   for(let j=n+1;j<=m+1;j++)if(eligible[j-1]%3n===0n)R.push(j);
   ck(R.length>0,"3-threshold interval lacks eligible update");
   witnessRanges.push([n,m,R]);
 }
 for(const [a,n] of two)ck(BigInt(n)<=3n*a-4n,"2-power time bound failed");
 for(const [a,n] of three)ck(BigInt(n)<=3n*(2n**(2n*a-4n))-3n,"3-power time bound failed");
 let overlap=0, reuse=new Map;
 for(const [n,m,js] of witnessRanges)for(const j of js)reuse.set(j,1+(reuse.get(j)||0));
 for(const v of reuse.values())overlap=Math.max(overlap,v);
 ck(overlap<=2,"bound on overlapping 3-witness ranges failed");
 const m6=[1,1,2,1,3,4];
 for(let i=0;i<m6.length;i++){
   const a=m6[i],b=m6[(i+1)%6],c=m6[(i+2)%6];ck((a+b)%6!==0,"mod 6 word sum wrong");
   for(const p of [2,3]){ck([a,b,c].filter(x=>x%p===0).length<=1,"mod6 support collision");ck(c%p!==0||(a+b)%p===0,"mod 6 eligibility error");}
 }
 return {requested:target,verified:title.length,stop,first30:title.slice(0,30).map(String),max:max.toString(),maxSum:maxSum.toString(),directRadicalScans:scans,overshootCount:overs,windowCounts:tr,maxGapEvenEligibleUpdates:maxEvenGap,powersTwo:two.map(([x,n])=>[String(x),n]),powersThree:three.map(([x,n])=>[String(x),n]),alternatingTwoPowerRangesAudited:witnessRanges.length,maximumRangeOverlap:overlap,modSixWord:m6};
}

console.log(JSON.stringify(run(2000),null,2));
