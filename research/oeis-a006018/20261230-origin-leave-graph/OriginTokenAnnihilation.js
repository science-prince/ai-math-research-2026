"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto");
const mod=(x,p)=>(x%p+p)%p,b=x=>x===0?2:x===2?0:x;
function literalLower(Q,limit){
 let C=Array.from({length:Q+1},(_,i)=>[b(i)]),U=Array.from({length:Q+1},(_,i)=>new Set([b(i)])),seen=new Map(),R=Q+1;
 function key(n){let f=n-R,parts=[];for(let i=1;i<=Q;i++){
  for(let z=0;z<f;z++)assert(U[i].has(z),JSON.stringify({n,i,z}));
  parts.push([...U[i]].filter(z=>z>=f).map(z=>z-f).sort((a,b)=>a-b).join(","));
 }return parts.join(";");}
 for(let n=1;n<limit;n++){
  if(n>R+2){let k=key(n);if(seen.has(k)){let J=seen.get(k);return {C,J,P:n-J,relativeKey:k};}seen.set(k,n);}
  let lower=new Set([b(n)]);C[0].push(b(n));
  for(let i=1;i<=Q;i++){let y=0;while(U[i].has(y)||lower.has(y))y++;U[i].add(y);lower.add(y);C[i].push(y);}
 }
 throw Error("lower no return");
}
function early(k,X,lim){
 let m=4*k,L=m+3,T=L+1,t=2*m-1,Q=t+6,q=Q+1,{C,J,P,relativeKey}=literalLower(Q,lim),gap=new Int16Array(P);
 for(let j=0;j<P;j++){let x=J+j,S=new Set(Array.from({length:2*L+1},(_,i)=>x-L+i));for(let a=0;a<=Q;a++)assert(S.delete(C[a][x]));assert.equal(S.size,1);gap[j]=[...S][0]-x;}
 let F=x=>x+gap[mod(x-J,P)],V=x=>F(x+T),Vi=x=>F(x)-T,N0=0;
 for(let x=0;x<J+P;x++){let S=new Set(Array.from({length:2*L+1},(_,i)=>x-L+i).filter(y=>y!==F(x))),ok=S.size===Q+1;
  for(let a=0;a<=Q;a++)ok=S.delete(C[a][x])&&ok;
  let inner=new Set(Array.from({length:2*m-1},(_,i)=>x-m+1+i)),innerOK=true;for(let a=0;a<t;a++)innerOK=inner.delete(C[a][x])&&innerOK;
  if(!ok||S.size||!innerOK||inner.size)N0=x+1;}
 for(let x=0;x<P;x++)assert.equal(F(F(x)),x);
 // Last row ONLY through X-1. No future final-row states/cells are computed.
 let H=[b(q)],used=new Set(H),cuts=[],badEnd=-1;
 for(let x=1;x<X;x++){
  if(x>=N0){let pending=[...used].filter(y=>y>=x),max=pending.length?Math.max(...pending):x-1;
   let bad=H.reduce((z,y,i)=>Math.abs(y-i)>T?Math.max(z,y,i):z,-1);
   if(max<=x+T-1)cuts.push({Y:x,max,oldBadEnd:bad,M:Math.max(N0,x,bad+1)});
  }
  let low=new Set(C.map(a=>a[x])),y=0;while(used.has(y)||low.has(y))y++;H.push(y);used.add(y);
 }
 assert.equal(H.length,X);
 let starts=cuts.filter(c=>c.M+4*T<=X),chosen=starts[0];if(!chosen){console.log(JSON.stringify({k,J,P,N0,X,cuts}));return;}
 // Exact V labels by walking forward/back from each crossing of 0 until exceeding full periodic lift.
 const reps=[];for(let x=-2*T;x<0;x++)if(V(x)>=0)reps.push(x);
 assert.equal(reps.length,T);
 const lab=new Map(),cycle=[],winding=[];
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 // Quotient V cycles: enough to recover the common pure-period lift.
 let seen=new Set(),lcm=1;
 for(let a=0;a<P;a++)if(!seen.has(a)){let x=a,steps=0;do{let r=mod(x,P);assert(!seen.has(r));seen.add(r);let y=V(x);assert(y>x&&Vi(y)===x);x=y;steps++;}while(mod(x,P)!==a);let w=(x-a)/P;assert(Number.isInteger(w)&&w>0);lcm=lcm/gcd(lcm,w)*w;cycle.push([a,steps,w]);}
 let W=P*lcm;
 for(let j=0;j<T;j++){let x=reps[j];do{let z=mod(x,W);assert(!lab.has(z));lab.set(z,j);x=V(x);}while(mod(x,W)!==mod(reps[j],W));assert.equal(x-reps[j],W);}
 assert.equal(lab.size,W);let ell=x=>lab.get(mod(x,W));
 let conflict=Array.from({length:T},()=>new Set());
 for(let x=0;x<W;x++){let a=ell(x),b=ell(x+T);conflict[a].add(b);conflict[b].add(a);}
 let compatible=[];for(let i=0;i<T;i++)for(let j=i+1;j<T;j++)if(!conflict[i].has(i)&&!conflict[j].has(j)&&!conflict[i].has(j))compatible.push([i,j]);
 let refCross=0;for(let x=-L;x<0;x++)if(F(x)>=0)refCross++;assert.equal(refCross%2,0);
 // For each strand the unique V arrow crossing X depends only on lower F.
 let retained=[],arrows=[];
 for(let x=X-2*T;x<X;x++)if(V(x)>=X){
  let y=x+T,z=V(x),isLong=H[x]===y,half=isLong&&y<X&&z-T>=0&&z-T<X&&H[z-T]===z;
  if(isLong&&!half)retained.push(ell(x));arrows.push({x,y,z,j:ell(x),isLong,half});
 }
 assert.equal(arrows.length,T);assert.equal(new Set(retained).size,retained.length);
 let survivingPairs=compatible.filter(([a,b])=>retained.includes(a)&&retained.includes(b));
 let witnesses=[];for(let a of retained)for(let b of retained)if(a<=b&&conflict[a].has(b)){
  for(let x=0;x<W;x++)if((ell(x)===a&&ell(x+T)===b)||(ell(x)===b&&ell(x+T)===a)){witnesses.push([a,b,x,ell(x),x+T,ell(x+T)]);break;}
 }
 let olderMax=Math.max(...C.flatMap(a=>a.slice(0,chosen.M)),...H.slice(0,chosen.M));assert(olderMax<X);
 assert.equal(chosen.M+4*T,X);assert.equal(survivingPairs.length,0);assert.equal(retained.length,2);assert(witnesses.some(w=>w[0]!==w[1]));
 let graphDigest=crypto.createHash("sha256").update(JSON.stringify([...conflict].map(s=>[...s].sort((a,b)=>a-b)))).digest("hex");
 let initial=retained.slice(),predict=new Set(initial),events=[],snapshots=new Map([[X,[...predict].sort((a,b)=>a-b)]]);
 for(let c=X;c<X+W;c++){
  let z=F(c);
  if(z>c){let i=ell(c-T),j=ell(z-T);assert(i!==j);if(predict.has(i)&&predict.has(j)){
    events.push({c,z,cut:c+1,i,j,starts:[c-T,z-T]});predict.delete(i);predict.delete(j);
  }}
  if(c<200)snapshots.set(c+1,[...predict].sort((a,b)=>a-b));
 }
 for(let a of predict)for(let b of predict)assert(!conflict[a].has(b));
 console.log(JSON.stringify({predictionFromOnly:H.length-1,initial,events,final:[...predict],W}));
 // Independent posterior diagnostic only: after prediction is completely recorded, compute actual suffix.
 let firstZero=null,checked=0;
 for(let n=X;n<=200;n++){
  let actual=[];
  for(let x=n-2*T;x<n;x++)if(V(x)>=n&&H[x]===x+T){
   let z=V(x),half=x+T<n&&z-T<n&&H[z-T]===z;if(!half)actual.push(ell(x));
  }
  actual.sort((a,b)=>a-b);assert.deepEqual(actual,snapshots.get(n));if(actual.length===0&&firstZero===null)firstZero=n;checked++;
  if(n===200)break;
  let low=new Set(C.map(a=>a[n])),y=0;while(used.has(y)||low.has(y))y++;H.push(y);used.add(y);
 }
 console.log(JSON.stringify({posteriorActualThrough:H.length-1,firstZero,checked}));
 let historyDigest=crypto.createHash("sha256").update(H.slice(0,X).join(",")).digest("hex");
 console.log(JSON.stringify({k,J,P,N0,X,chosen,relativeKey,computedLastColumns:X-1,arrows,retained,halfCheck:arrows.filter(a=>a.isLong).map(a=>[a.z-T,H[a.z-T],a.z]),compatible,survivingPairs,witnesses,olderMax,refCross,W,graphDigest,historyDigest,certified:survivingPairs.length===0}));
}
early(1,86,2000);

function syntheticMasks(){
 let T=8,L=7,P=72,word=[-7,-7,-7,7,-7,-7,-7,5,7,7,-7,7,-5,7,7,-7,-7,7,-7,7,-7,-7,7,7,-7,7,-7,7,7,-7,-7,5,-7,7,-7,-7,-5,7,7,7,-7,7,7,7,-7,-7,-7,7,-7,-7,-7,7,7,7,-7,7,7,7,-7,-7,-7,7,-7,-7,-7,7,7,7,-7,7,7,7];
 let N=x=>mod(x,12)===0?x-5:x+7,R=x=>mod(x,12)===7?x+5:x-7,F=x=>x+word[mod(x,P)]===N(x)?R(x):N(x),V=x=>F(x+T);
 let seen=new Set(),lcm=1;function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 for(let a=0;a<P;a++)if(!seen.has(a)){let x=a;do{let r=mod(x,P);assert(!seen.has(r));seen.add(r);x=V(x);}while(mod(x,P)!==a);let w=(x-a)/P;lcm=lcm/gcd(lcm,w)*w;}
 let W=P*lcm,reps=[],label=new Map();for(let x=-2*T;x<0;x++)if(V(x)>=0)reps.push(x);
 for(let j=0;j<reps.length;j++){let x=reps[j];do{let a=mod(x,W);assert(!label.has(a));label.set(a,j);x=V(x);}while(mod(x,W)!==mod(reps[j],W));assert.equal(x-reps[j],W);}
 assert.equal(label.size,W);let ell=x=>label.get(mod(x,W));
 let stats={W,masks:0,cuts:0,nonemptyInitial:0,actualDeaths:0,nonemptyFinal:0,example:null};
 const X=48,end=X+W+2*T;
 function pc(w){let x=0;while(w){w&=w-1;x++;}return x;}
 for(let mask=0;mask<1<<T;mask++)if(pc(mask)%2===0){
  let H=[],pending=new Map();for(let y=0;y<T;y++)if(mask>>y&1)pending.set(y,-T-y);
  let predict=null,events=[];
  function token(n){let a=[];for(let x=n-2*T;x<n;x++)if(V(x)>=n&&H[x]===x+T){let z=V(x);if(!(x+T<n&&z-T<n&&H[z-T]===z))a.push(ell(x));}return a.sort((a,b)=>a-b);}
  for(let x=0;x<=end;x++){
   if(x>=X){
    let act=token(x);if(x===X){predict=new Set(act);if(act.length)stats.nonemptyInitial++;}
    assert.deepEqual(act,[...predict].sort((a,b)=>a-b));stats.cuts++;
    let z=F(x);if(z>x){let i=ell(x-T),j=ell(z-T);assert(i!==j);if(predict.has(i)&&predict.has(j)){predict.delete(i);predict.delete(j);events.push([x+1,i,j]);stats.actualDeaths++;}}
   }
   if(x>end-1)break;
   if(pending.has(x)){H[x]=pending.get(x);pending.delete(x);}else{let f=F(x),y=f>x&&!pending.has(f)?f:x+T;assert(!pending.has(y));H[x]=y;pending.set(y,x);}
   if(x>=2*T){let y=H[x];assert(Math.abs(y-x)<=T);assert(y===F(x)||Math.abs(y-x)===T);for(let z of [F(x),x-T,x+T])if(z<y){assert(z<x?H[z]<x:pending.has(z),JSON.stringify({mask,x,z,y}));}}
  }
  if(predict.size)stats.nonemptyFinal++;if(events.length&&!stats.example)stats.example={mask,events};stats.masks++;
 }
 console.log(JSON.stringify(stats));
}
syntheticMasks();
