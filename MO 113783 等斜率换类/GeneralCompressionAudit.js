// General compression: direct old-orbit BFS versus symbolic word congruence/CRT reconstruction.
const ck=(b,s)=>{if(!b)throw Error(s)};
const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t}return a};
const lcm=(a,b)=>a/gcd(a,b)*b;
const md=(a,m)=>(a%m+m)%m;
const trans=([m,r,s],x)=>{const v=x%m;return v===r?x+s-r:v===s?x+r-s:x};
function inverse(a,n){
  if(n===1)return 0;
  let r=n,z=md(a,n),u=0,v=1;
  while(z){let d=Math.floor(r/z);[r,z]=[z,r-d*z];[u,v]=[v,u-d*v]}
  ck(r===1,"inverse not coprime");return md(u,n);
}
function linear(a,b,m){
 const g=gcd(a,m);if(b%g!==0)return null;
 const q=m/g;return [md((b/g)*inverse(a/g,q),q),q];
}
function meet(h,j){
 if(!h||!j)return null;
 const [r,q]=h,[s,p]=j,t=linear(q,s-r,p);if(!t)return null;
 return [md(r+q*t[0],q*t[1]),q*t[1]];
}
const res={families:0,vertexCount:0,contactStarts:0,directQuotientEdges:0,symbolicTypes:0,symbolicProgressionStarts:0,maxLength:0,maxQ:0,maxAbsoluteQuotientJump:0,maxModePeriod:0,minGenerators:99,maxGenerators:0,maximumTies:0};
const edge=(k,l)=>Math.min(k,l)+":"+Math.max(k,l);
function test(v){
 v=v.slice().sort((a,b)=>a[0]-b[0]);const [M,c0,c1]=v.at(-1),C=[c0,c1],a=v.slice(0,-1);
 const Q=v.reduce((p,z)=>lcm(p,z[0]),1),K=Q/M;
 res.families++;res.vertexCount+=Q;res.contactStarts+=2*K;
 res.maxQ=Math.max(res.maxQ,Q);res.minGenerators=Math.min(res.minGenerators,v.length);res.maxGenerators=Math.max(res.maxGenerators,v.length);
 if(v.at(-2)[0]===M)res.maximumTies++;
 const types=new Map(),direct=new Set(),symbolic=new Set();
 for(let eta=0;eta<2;eta++)for(let k=0;k<K;k++){
   const x=M*k+C[eta],prev=new Int32Array(Q).fill(-2),labels=new Int32Array(Q),queue=[x];
   prev[x]=-1;
   for(let t=0;t<queue.length;t++){
     const y=queue[t];
     for(let j=0;j<a.length;j++){
       const z=trans(a[j],y);ck(z>=0&&z<Q,"old component crossed common block");
       if(prev[z]!==-2)continue;prev[z]=y;labels[z]=(z>y?1:-1)*(j+1);queue.push(z);
     }
   }
   for(let ep=0;ep<2;ep++)for(let l=0;l<K;l++){
     if(k===l)continue;const y=M*l+C[ep];if(prev[y]===-2)continue;direct.add(edge(k,l));
     let z=y;const word=[];
     while(prev[z]>=0){word.push(labels[z]);z=prev[z]}
     ck(z===x,"bad BFS path with marked origin");word.reverse();
     const key=eta+":"+ep+":"+word.join(",");
     if(!types.has(key))types.set(key,[eta,ep,word]);
   }
 }
 for(const [eta,ep,word] of types.values()){
   let delta=0, sol=[0,1];
   for(const j of word){
     const [m,r,s]=a[Math.abs(j)-1], from=j>0?r:s,to=j>0?s:r;
     sol=meet(sol,linear(M,from-C[eta]-delta,m));delta+=to-from;
   }
   const d=(delta+C[eta]-C[ep])/M;
   ck(Number.isInteger(d)&&d!==0&&Math.abs(d)<=word.length&&sol!==null&&K%sol[1]===0,"bad symbolic size, solvability or period");
   res.maxLength=Math.max(res.maxLength,word.length);
   res.maxModePeriod=Math.max(res.maxModePeriod,sol[1]);
   res.maxAbsoluteQuotientJump=Math.max(res.maxAbsoluteQuotientJump,Math.abs(d));
   for(let k=sol[0];k<K;k+=sol[1]){
     const l=k+d;ck(l>=0&&l<K,"symbolic word crossed common block");
     symbolic.add(edge(k,l));res.symbolicProgressionStarts++;
   }
 }
 ck(direct.size===symbolic.size&&[...direct].every(e=>symbolic.has(e)),"symbolic and direct edges differ");
 res.directQuotientEdges+=direct.size;res.symbolicTypes+=types.size;
}
function run(){
 let seed=43216;const rand=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 for(let st=0;st<400;st++){
   const r=4+(st%5),v=[];
   for(let j=0;j<r;j++){
     const m=2+rand(7),x=rand(m);let y=rand(m-1);if(y>=x)y++;
     v.push([m,Math.min(x,y),Math.max(x,y)]);
   }
   test(v);
 }
 return res;
}

console.log(JSON.stringify(run(),null,2));
