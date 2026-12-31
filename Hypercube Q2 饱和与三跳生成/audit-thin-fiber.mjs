// Node >= 18, no dependencies. Independent finite audit, not an extrapolation.
"use strict";
const ok=(v,msg)=>{if(!v)throw Error(msg);};
const popParity=v=>{let b=0;for(;v;v&=v-1)b^=1;return b;};
const get=(M,v,i)=>(M[v]>>>i)&1;
function put(M,v,i){M[v]|=1<<i;M[v^(1<<i)]|=1<<i;}
function* edges(d){for(let i=0;i<d;i++)for(let v=0;v<1<<d;v++)if(!(v&(1<<i)))yield [v,i];}
function detour(M,v,i){
 const w=v^(1<<i);
 let J=(M[v]&M[w])&~(1<<i);
 while(J){const b=J&-J;if(M[v^b]&(1<<i))return true;J^=b;}
 return false;
}
function alternate(M,d){
 // Independent square enumeration: a square is identified by two axes and its lower corner.
 const X=new Uint32Array(M.length);let full=0,triples=0;
 for(let i=0;i<d;i++)for(let j=i+1;j<d;j++){
   const a=1<<i,b=1<<j;
   for(let u=0;u<M.length;u++)if(!(u&(a|b))){
     const m=get(M,u,i)|(get(M,u,j)<<1)|(get(M,u^a,j)<<2)|(get(M,u^b,i)<<3);
     if(m===15)full++;
     else if(m===14){X[u]|=a;triples++;}
     else if(m===13){X[u]|=b;triples++;}
     else if(m===11){X[u^a]|=b;triples++;}
     else if(m===7){X[u^b]|=a;triples++;}
   }
 }
 return {X,full,triples};
}
function greedy(R){
 const M=new Uint32Array(1<<R);
 for(const [v,i] of edges(R))if(!detour(M,v,i))put(M,v,i);
 const D=alternate(M,R);
 ok(!D.full,"initial factor is square-free");
 for(const [v,i] of edges(R))if(!get(M,v,i))ok(get(D.X,v,i),"initial factor saturated");
 return M;
}
function relative(R,M,F){
 const N=1<<R, E=[...edges(R)].filter(([v,i])=>get(M,v,i));
 const fm=[...edges(R)].filter(([v,i])=>get(F,v,i)).length;
 if(!R)return {T:new Uint32Array(1),m:0,fm,intersection:0,lost:0,added:0,actions:0};
 let best=Infinity, arg=null,sum=0;
 for(let c=0;c<R;c++){
   const rot=v=>((v<<c)|(v>>>(R-c)))&(N-1);
   const Es=E.map(([v,i])=>[rot(v),(i+c)%R]);
   for(let t=0;t<N;t++){
     let o=0;for(const [v,i] of Es)o+=get(F,v^t,i);
     sum+=o;if(o<best){best=o;arg={Es,t,c};}
   }
 }
 ok(sum*(R*N/2)===(R*N)*E.length*fm,"exact automorphism overlap mean");
 ok(best*(R*N/2)<=E.length*fm,"minimum <= mean");
 const T=new Uint32Array(N);
 for(const [v,i] of arg.Es)if(!get(F,v^arg.t,i))put(T,v^arg.t,i);
 const d1=alternate(T,R);let lost=0,ne=0;
 for(const [v,i] of edges(R)){
   ok(!(get(F,v,i)&&get(T,v,i)),"relative graph uses allowed edges only");
   if(get(T,v,i))ne++;
   else if(!get(F,v,i)&&!get(d1.X,v,i))lost++;
 }
 ok(!d1.full && E.length-ne===best && lost<=(R-1)*best,"removed-edge witness bound");
 let added=0;
 for(const [v,i] of edges(R))if(!get(F,v,i)&&!get(T,v,i)&&!detour(T,v,i)){put(T,v,i);added++;}
 const d2=alternate(T,R);
 ok(!d2.full&&added<=lost,"relative completion remains square-free and bounded");
 for(const [v,i] of edges(R))if(!get(F,v,i)&&!get(T,v,i))
  ok(get(d2.X,v,i)&&detour(T,v,i),"relative saturation cross-audit");
 ok(N*(ne+added)<=N*E.length+2*E.length*fm,"relative cost after clearing denominator");
 return {T,m:E.length,fm,intersection:best,lost,added,actions:R*N,shift:arg.t,rotation:arg.c};
}
function remainder(R){
 const M=greedy(R);
 const {T,...o}=relative(R,M,M);
 return {copy:[M,T],...o};
}
const syn=v=>{let z=0;for(let i=1;v;i++,v>>>=1)if(v&1)z^=i;return z;};
const hub=x=>x<=2;
const type=x=>Number(x!==0);
const marked=x=>popParity(x&3)?2:1;
const fh=(x,y)=>x===0||y===0||(!hub(x)&&y===marked(x))||(!hub(y)&&x===marked(y));
function shape(d){
 let p=4;while(d>=4*p-2)p*=2;
 return d<3*p-2?[p-1,p-1]:[2*p-1,p-1];
}
const rm=new Map();
for(let k=0;k<=8;k++)rm.set(k,remainder(k));
function build(d,r,s){
 const R=d-r-s,K=r+s,N=1<<d,A=(1<<r)-1,B=(1<<s)-1,L=(1<<K)-1, p=r+1,q=s+1;
 const M=new Uint32Array(N),sx=new Uint8Array(1<<K),sy=new Uint8Array(1<<K),cls=new Uint8Array(1<<K);
 const dec=rm.get(R);
 for(let v=0;v<=L;v++){
   sx[v]=syn(v&A); sy[v]=syn((v>>>r)&B);
   cls[v]=Number(hub(sx[v]))+2*Number(hub(sy[v])); // 0 outside both, 1 active, 2 passive, 3 both
 }
 let base=0,decor=0,initialCovered=0,crit=0,critDouble=0,critThin=0,added=0,finalMissing=0,altSquareChecked=0;
 for(const [v,i] of edges(d)){
   const u=v&L,w=(v^(1<<i))&L;
   if(cls[u]===3||cls[w]===3)continue;
   let chosen=false;
   if(i<r && !hub(sy[u])) chosen=fh(sx[u],sx[w]);
   if(r<=i&&i<K&&!hub(sx[u]))chosen=fh(sy[u],sy[w]);
   if(i>=r&&hub(sx[u])&&type(sx[u])===popParity(v>>>r))chosen=true;
   if(i<r&&hub(sy[u])){
      // Use the previous outside-B fixed-bit parity, but retain no B-gated R edges.
      if(type(sy[u])===popParity((v&A)|((v>>>K)<<r)))chosen=true;
   }
   if(chosen){put(M,v,i);base++;}
   if(i>=K&&cls[u]===2&&get(dec.copy[popParity(u)],v>>>K,i-K)){
      ok(!get(M,v,i),"thin and active gates disjoint");put(M,v,i);decor++;
   }
 }
 const X0=alternate(M,d);
 ok(X0.full===0,"initial graph square-free");
 let thinFibers=0;for(let u=0;u<=L;u++)if(cls[u]===2)thinFibers++;
 ok(thinFibers*p*q===3*(p-3)*(1<<K),"passive fiber count");
 ok(4*p*q*base<=(16*p*q-16*p-16*q+3*(d-r)*q+3*r*p)*N,"asymmetric gate cost");
 const todo=[];
 for(const [v,i] of edges(d)){
   if(get(M,v,i))continue;
   const u=v&L,w=(v^(1<<i))&L, a=detour(M,v,i);
   ok(a===Boolean(get(X0.X,v,i)),"initial local witness and square audit agree");
   altSquareChecked++;
   if(a){initialCovered++;continue;}
   crit++;
   if(cls[u]===3||cls[w]===3)critDouble++;
   else if(i>=K&&cls[u]===2){critThin++;throw Error("relative or borrowed thin R witness missing");}
   else throw Error("nonexceptional missing edge lacks witness");
   todo.push([v,i]);
 }
 ok(crit===critDouble+critThin&&critDouble*p*q<=9*d*N&&critThin<=R*dec.intersection*thinFibers,
    "all exceptional edge counts");
 ok(decor+critThin<=(dec.m+R*dec.intersection)*thinFibers,"thin total bound");
 for(const [v,i] of todo)if(!detour(M,v,i)){put(M,v,i);added++;}
 const X1=alternate(M,d);
 ok(X1.full===0,"final graph square-free");
 for(const [v,i] of edges(d))if(!get(M,v,i)){
   ok(detour(M,v,i)&&get(X1.X,v,i),"every final missing edge saturated by both audits");
   finalMissing++;
 }
 ok(base+decor+added+finalMissing===N*d/2,"exact host partition");
 return {d,r,s,R,thinFibers,base,decor,initialCovered,critDouble,critThin,added,finalMissing,altSquareChecked,
 digest:(base+decor+added)/N};
}
const logs=[];
for(let d=6;d<=18;d++){const [r,s]=shape(d);logs.push(build(d,r,s));}
for(const [d,r,s] of [[12,3,3],[14,3,3],[15,7,3],[16,3,7],[17,7,3],[18,7,3]])logs.push(build(d,r,s));
let dimChecks=0;
for(let P=4;P<=2**25;P*=2){
 for(const d of [2*P-2,3*P-3,3*P-2,4*P-3]){
   const [r,s]=shape(d),p=r+1,q=s+1;
   ok(r+s<=d&&p>=q,"ratio switch and active orientation");
   const [D,A,B,X]=[d,p,q,r].map(BigInt);
   const den=4n*A*B;
   const base=16n*A*B-16n*A-16n*B+3n*(D-X)*B+3n*X*A;
   ok(4n*base<=25n*den,"exact leading bound all threshold endpoints");
   ok((D-X)*B+X*A<=3n*A*B,"unweighted gate ratio at most three");
   dimChecks++;
 }
}
const total=Object.fromEntries(["initialCovered","critThin","critDouble","finalMissing","altSquareChecked"].map(k=>[k,logs.reduce((a,x)=>a+x[k],0)]));
// Full-graph square masks, independent of the directional-detour implementation.
function catalog(d){
 const N=1<<d, E=[...edges(d)], indices=new Map();
 E.forEach(([v,i],j)=>indices.set(d*v+i,j));
 function eid(v,i){return indices.get(d*v+i);}
 const squares=[];
 for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)for(let v=0;v<N;v++)if(!(v&((1<<i)|(1<<j))))
   squares.push(((1<<eid(v,i))|(1<<eid(v,j))|(1<<eid(v^(1<<i),j))|(1<<eid(v^(1<<j),i)))>>>0);
 const ALL=E.length===32?0xffffffff:(1<<E.length)-1;
 function sat(M){
   let C=M;
   for(const S of squares){
     const absent=(S&~M)>>>0;
     if(!absent)return false;
     if(!(absent&(absent-1)))C|=absent;
   }
   return (C>>>0)===ALL;
 }
 return {E,eid,sat};
}
let maskCount=0,layerChecks=0;
const layerStats=[];
for(let d=0;d<=3;d++){
 const {E,sat}=catalog(d), N=1<<d, H=catalog(d+1), SM=[], M=greedy(d);
 for(let mask=0;mask<1<<E.length;mask++){
   const Z=new Uint32Array(N);
   for(let i=0;i<E.length;i++)if(mask>>i&1)put(Z,...E[i]);
   relative(d,M,Z);maskCount++;
   if(sat(mask)){
      let lo=0,hi=0;
      for(let i=0;i<E.length;i++)if(mask>>i&1){
         const [v,j]=E[i];
         lo|=1<<H.eid(v,j);hi|=1<<H.eid(v^N,j);
      }
      SM.push({Z,lo,hi});
   }
 }
 const V=Array.from({length:1<<N},(_,T)=>{
   let P=0;
   for(let v=0;v<N;v++)if(T>>v&1)P|=1<<H.eid(v,d);
   return P;
 });
 let okLifts=0;
 for(let i=0;i<SM.length;i++)for(let j=i;j<SM.length;j++){
   const X=SM[i],Y=SM[j], adj=Array.from({length:N},(_,v)=>{
     let e=X.Z[v]&Y.Z[v],a=0;
     while(e){const b=e&-e;e^=b;a|=1<<(v^b);}
     return a;
   });
   for(let T=0;T<1<<N;T++){
     let independent=true,C=T, size=0;
     for(let v=0;v<N;v++)if(T>>v&1){size++;C|=adj[v];if(adj[v]&T)independent=false;}
     const cond=independent&&C===(1<<N)-1;
     ok(cond===H.sat(X.lo|Y.hi|V[T]),"fixed-layer H iff independent domination");
     if(cond){ok(size*(d+1)>=N,"frozen-layer capacity");okLifts++;}
     layerChecks++;
   }
 }
 layerStats.push({d,saturatedLayers:SM.length,okLifts});
}
console.log("remainder",JSON.stringify([...rm].map(([R,{copy,...x}])=>({R,...x}))));
console.log("examples",JSON.stringify(logs));
console.log("totals",JSON.stringify({constructed:logs.length,dimChecks,arbitraryForbiddenMasks:maskCount,frozenLayerChecks:layerChecks,layerStats,...total}));
