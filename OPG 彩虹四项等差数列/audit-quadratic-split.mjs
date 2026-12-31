// Node >=18, deterministic finite certificate through p=419 for index two only.
"use strict";
const ck=(x,s)=>{if(!x)throw Error(s);};
const seq=n=>Array.from({length:n},(_,i)=>i);
function roots(p){let g=2;
 const e=()=>{const A=new Uint8Array(p);let j=0,x=1;while(!A[x]){A[x]=1;x=x*g%p;j++;}return j;};
 while(e()<p-1)g++;
 return g;
}
const prime=p=>{if(p<2)return false;for(let v=2;v*v<=p;v++)if(p%v===0)return false;return true;};
function prep(p,mode=0){
 const q=Math.floor(p/4),h=(p-1)/2,g=roots(p),X=[],Y=[],ix=new Int32Array(p).fill(-1),iy=new Int32Array(p).fill(-1);
 for(let v=1,i=0;i<h;i++,v=v*g%p*g%p){ix[v]=i;X.push(v);iy[v*g%p]=i;Y.push(v*g%p);}
 const lo=p%4===1?q-1:q,hi=h-lo;
 const entries=Array.from({length:h*h},()=>[]);
 const by0=[];
 function add(s){
  const A=s.map(x=>ix[x]).filter(x=>x>=0).sort((i,j)=>i-j),B=s.map(x=>iy[x]).filter(x=>x>=0).sort((i,j)=>i-j);
  if(s.includes(0)){if(A.length&&B.length)by0.push([A,B]);return;}
  if(A.length!==2)return;
  const [i,j]=A,[x,y]=B;
  const e=x*h+y;
  if(!entries[i*h+j].includes(e)){entries[i*h+j].push(e);entries[j*h+i].push(e);}
 }
 if(mode===0)for(let r=1;r<=h;r++)for(let a=0;a<p;a++)add([a,(a+r)%p,(a+2*r)%p,(a+3*r)%p]);
 else for(let u=0;u<p;u++)for(let v=u+1;v<p;v++)add([(2*u-v+p)%p,u,v,(2*v-u+p)%p]);
 return {p,q,h,g,X,Y,ix,iy,lo,hi,entries,by0};
}
function solve(Q,maxNodes=150000,deadline=Infinity){
 const {p,h,lo,hi,entries}=Q;
 const C=new Int8Array(h).fill(-1),P=new Int16Array(h),S=new Int16Array(h).fill(1), H=[],st=[];
 const I=new Int16Array(h*h),cap=hi;
 let nodes=0,edges=0,sp=0,prunes=0,sol=null,forced=0,dead=false,aborted=false;
 for(let i=0;i<h;i++)P[i]=i;
 const find=u=>{while(P[u]!==u)u=P[u];return u;};
 function bulk(u,w){
   for(const b of entries[u*h+w]){
     edges++;
     let x=find(Math.floor(b/h)),y=find(b%h);if(x===y)continue;
     if(S[x]<S[y])[x,y]=[y,x];
     if(S[x]+S[y]>cap)return false;
     H.push(y);P[y]=x;S[x]+=S[y];
   }
   return true;
 }
 function unroll(l){while(H.length>l){const b=H.pop(),a=P[b];P[b]=b;S[a]-=S[b];}}
 const goodSize=((1n<<BigInt(hi+1))-1n)^((1n<<BigInt(lo))-1n);
 function canSize(){sp++;let z=1n;for(let x=0;x<h;x++)if(P[x]===x)z|=z<<BigInt(S[x]);return Boolean(z&goodSize);}
 let q0=0,q1=0,hd=0;
 function place(i,c){
   if(c===0 ? q0===hi : q1===hi)return false;
   for(const j of st)if(C[j]!==c&&!bulk(i,j))return false;
   return true;
 }
 function push(i,b){C[i]=b;if(b)q1++;else q0++;st.push(i);}
 function pop(){const i=st.pop();if(C[i])q1--;else q0--;C[i]=-1;}
 function check(){
   nodes++;
   if(nodes>maxNodes||((nodes&255)===1&&Date.now()>deadline)){aborted=true;return;}
   if(!canSize()){prunes++;return;}
   if(st.length===h){sol=Array.from(C);dead=true;return;}
   let i=-1,best=-Infinity;
   for(let x=0;x<h;x++)if(C[x]<0){
     let a=0,b=0;
     for(const z of st)if(C[z])a+=entries[x*h+z].length;else b+=entries[x*h+z].length;
     let score=3*Math.min(a,b)+Math.max(a,b);
     if(q0===hi)score=b;if(q1===hi)score=a;
     if(score>best){best=score;i=x;}
   }
   const opts=q0<q1?[0,1]:[1,0], h0=H.length;
   for(const c of opts){
     if(place(i,c)){push(i,c);check();pop();}
     else prunes++;
     unroll(h0);
     if(dead||aborted)break;
   }
 }
 push(0,0);
 if(place(1,1)){push(1,1);check();}
 else prunes++;
 return {p,h,nodes,edges,sp,prunes,sol,aborted,result:aborted?"budget":sol?"relaxed-SAT":"UNSAT"};
}
function fast(Q,maxNodes=1000000,deadline=Infinity){
 const {p,h,lo,hi,entries}=Q;
 // Select the generator of the same square group having the largest initial pair completion list.
 const units=[];
 const gcd=(u,v)=>v?gcd(v,u%v):u;
 for(let i=1;i<h;i++)if(gcd(i,h)===1)units.push(i);
 units.sort((i,j)=>entries[j].length-entries[i].length||i-j);
 const j0=units[0],w=seq(h).map(i=>i*j0%h);
 const adj=w.map(x=>w.map(y=>entries[x*h+y]));
 const C=new Int8Array(h).fill(-1),P=new Int16Array(h),S=new Int16Array(h).fill(1), H=[],st=[];
 const score0=new Int16Array(h),score1=new Int16Array(h),bestSizes=((1n<<BigInt(hi+1))-1n)^((1n<<BigInt(lo))-1n);
 let nodes=0,checks=0,edges=0,prunes=0,sol=null,aborted=false,q0=0,q1=0;
 for(let i=0;i<h;i++)P[i]=i;
 const find=u=>{while(P[u]!==u)u=P[u];return u;};
 function unroll(l){while(H.length>l){const y=H.pop(),x=P[y];P[y]=y;S[x]-=S[y];}}
 function place(i,c,M){
   if(c===0 ? q0===hi : q1===hi)return false;
   let at=(i+1)%h, ln=1;
   while(at!==i&&C[at]===c){ln++;if(ln>M)return false;at=(at+1)%h;}
   at=(i+h-1)%h;
   while(at!==i&&C[at]===c){ln++;if(ln>M)return false;at=(at+h-1)%h;}
   for(const j of st)if(C[j]!==c)for(const b of adj[i][j]){
      edges++;
      let x=find(Math.floor(b/h)),y=find(b%h);if(x===y)continue;
      if(S[x]<S[y])[x,y]=[y,x];
      if(S[x]+S[y]>hi)return false;
      H.push(y);P[y]=x;S[x]+=S[y];
   }
   return true;
 }
 function push(i,b){
   C[i]=b;if(b)q1++;else q0++;st.push(i);
   const f=b?score1:score0, row=adj[i];for(let x=0;x<h;x++)f[x]+=row[x].length;
 }
 function pop(){
   const i=st.pop(),b=C[i];if(b)q1--;else q0--;C[i]=-1;
   const f=b?score1:score0,row=adj[i];for(let x=0;x<h;x++)f[x]-=row[x].length;
 }
 function canSize(){checks++;let z=1n;for(let i=0;i<h;i++)if(P[i]===i)z|=z<<BigInt(S[i]);return Boolean(z&bestSizes);}
 function look(M){
   nodes++;
   if(nodes>maxNodes||((nodes&511)===1&&Date.now()>deadline)){aborted=true;return;}
   if(st.length===h){if(canSize())sol=Array.from(C);else prunes++;return;}
   let i=-1,best=-1;
   for(let x=0;x<h;x++)if(C[x]<0){
     const a=score0[x],b=score1[x];
     let v=a+b+2*Math.min(a,b);
     if(q0===hi)v=a;if(q1===hi)v=b;
     // Prefer points adjoining assigned positions to activate the longest-run cap.
     if(C[(x+1)%h]>=0)v++;if(C[(x+h-1)%h]>=0)v++;
     if(v>best){i=x;best=v;}
   }
   const e=score1[i]>=score0[i]?0:1, h0=H.length;
   for(const c of [e,1-e]){
     if(place(i,c,M)){push(i,c);look(M);pop();}else prunes++;
     unroll(h0);if(sol||aborted)break;
   }
 }
 const rs=[];
 for(let M=1;M<=hi;M++){
   if(M===1&&h%2)continue;
   const n0=nodes, before=H.length;
   let ok=true;
   const pattern=M===1?seq(h).map((i)=>[i,i%2]):[...seq(M).map(i=>[i,0]),[M,1],[h-1,1]];
   for(const [i,c] of pattern){
      if(!place(i,c,M)){ok=false;prunes++;break;}
      push(i,c);
   }
   if(ok)look(M);
   while(st.length)pop();unroll(before);
   rs.push([M,nodes-n0]);
   if(sol||aborted)break;
 }
 return {p,h,nodes,edges,checks,prunes,usedGenerator:Q.X[j0],sol,aborted,result:aborted?"budget":sol?"relaxed-SAT":"UNSAT",rs};
}

// Independent search: no longest-run assumption or DSU, always reconstruct B via midpoint-defined edges.
function bfs(Q,budget=500000){
 const {h,hi,lo,entries}=Q, S=new Int8Array(h).fill(-1), A=[0],B=[1];
 const bi=seq(h).map(i=>1n<<BigInt(i)), full=(1n<<BigInt(h))-1n;
 const mask=((1n<<BigInt(hi+1))-1n)^((1n<<BigInt(lo))-1n);
 S[0]=0; S[1]=1;
 let nodes=0,componentBuilds=0,terms=0;
 function comp(){
   const G=Array(h).fill(0n);
   for(const i of A)for(const j of B)for(const z of entries[i*h+j]){
     const x=Math.floor(z/h),y=z%h;G[x]|=bi[y];G[y]|=bi[x];terms++;
   }
   let used=0n,ss=1n;componentBuilds++;
   while(used!==full){
     let unseen=full^used, front=unseen&-unseen;
     let sz=0;used|=front;
     while(front){
       const z=front&-front,k=z.toString(2).length-1;
       front^=z;sz++;
       if(sz>hi)return false;
       const branch=G[k]&~used;front|=branch;used|=branch;
     }
     ss|=ss<<BigInt(sz);
   }
   return Boolean(ss&mask);
 }
 function visit(){
   nodes++;ck(nodes<=budget,"independent BFS budget exceeded");
   if(A.length>hi||B.length>hi||!comp())return false;
   if(A.length+B.length===h)return true;
   let i=-1,score=-1;
   for(let j=0;j<h;j++)if(S[j]<0){
     const a=A.reduce((s,x)=>s+entries[x*h+j].length,0),b=B.reduce((s,x)=>s+entries[x*h+j].length,0);
     const z=a+b+2*Math.min(a,b);
     if(z>score){score=z;i=j;}
   }
   S[i]=0;A.push(i);const x=visit();A.pop();S[i]=-1;if(x)return true;
   S[i]=1;B.push(i);const y=visit();B.pop();S[i]=-1;return y;
 }
 ck(!visit(),"independent BFS found relaxed coloring");
 return {p:Q.p,nodes,componentBuilds,terms};
}
// For the tiny cases check the actual center and exact four class sizes by raw enumeration.
function tiny(p){
 const Q=prep(p),{X,Y,h}=Q, C=new Uint8Array(p),q=Math.floor(p/4), progs=[];
 for(let u=0;u<p;u++)for(let v=u+1;v<p;v++)
  progs.push([(2*u-v+p)%p,u,v,(2*v-u+p)%p]);
 let balanced=0,min=Infinity;
 for(let a=0;a<1<<(h-1);a++)for(let b=0;b<1<<(h-1);b++){
   for(let i=0;i<h;i++){
     C[X[i]]=i>0?(a>>(i-1)&1):0;
     C[Y[i]]=2+(i>0?(b>>(i-1)&1):0);
   }
   const s=[0,0,0,0];for(let v=1;v<p;v++)s[C[v]]++;
   for(let z=0;z<4;z++){
     C[0]=z;s[z]++;
     if(s.every(v=>v===q||v===q+1)){
       balanced++;let r=0;
       for(const [a,u,v,b] of progs){
         if(((1<<C[a])|(1<<C[u])|(1<<C[v])|(1<<C[b]))===15)r++;
       }
       min=Math.min(min,r);ck(r>0,"tiny exact balanced counterexample");
     }
     s[z]--;
   }
 }
 ck(balanced>0,"nonvacuous tiny portfolio");
 return {p,balanced,min};
}
const small=[5,7,11,13,17].map(p=>{const st=Date.now();return {...tiny(p),ms:Date.now()-st};}), primary=[], second=[];
for(let p=19;p<=419;p++)if(prime(p)){
 const classStart=Date.now();
 const Q=prep(p,0),B=prep(p,1);
 let triples=0;
 for(let i=0;i<Q.entries.length;i++){
    const a=Q.entries[i],b=B.entries[i];ck(a.length===b.length&&a.every(t=>b.includes(t)),"two raw completion derivations agree");
    triples+=a.length;
 }
 const o=fast(Q,3000000,Infinity);
 ck(o.result==="UNSAT"&&!o.aborted,"primary relaxed full solve");
 let z=1,n=0;
 do{z=z*o.usedGenerator%p;n++;}while(z!==1&&n<=Q.h);
 ck(n===Q.h,"chosen element generates actual square group");
 primary.push({p,nodes:o.nodes,edges:o.edges,checks:o.checks,prunes:o.prunes,triples:triples/2,gen:o.usedGenerator,ms:Date.now()-classStart});
 if(p<=113){const st=Date.now();second.push({...bfs(B),ms:Date.now()-st});}
}
console.log("small exact center",JSON.stringify(small));
console.log("primary all primes",JSON.stringify(primary));
console.log("independent BFS",JSON.stringify(second));
console.log("totals",JSON.stringify({small:small.length,checkedPrimes:primary.length,through:primary.at(-1).p,
 nodes:primary.reduce((a,x)=>a+x.nodes,0), completionConstraints:primary.reduce((a,x)=>a+x.triples,0),
 BFSPrimes:second.length,BFSNodes:second.reduce((a,x)=>a+x.nodes,0),BFSthrough:second.at(-1).p}));
