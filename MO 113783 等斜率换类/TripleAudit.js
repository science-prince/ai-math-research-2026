// Exact two-route audit, MO 113783 integral triples. No external dependencies.
const chk=(b,s)=>{if(!b)throw Error(s)};
const gcd=(a,b)=>{while(b){const z=a%b;a=b;b=z}return a};
const lcm=(a,b)=>a/gcd(a,b)*b;
const md=(a,m)=>(a%m+m)%m;
const trans=([m,r,s],x)=>{const t=x%m; return t===r?x+s-r:t===s?x+r-s:x};
class UF{
 constructor(n){this.p=Int32Array.from({length:n},(_,i)=>i);this.n=new Int32Array(n).fill(1)}
 f(a){let b=a;while(this.p[b]!==b)b=this.p[b];while(a!==b){let c=this.p[a];this.p[a]=b;a=c}return b}
 u(a,b){a=this.f(a);b=this.f(b);if(a===b)return;if(this.n[a]>this.n[b]){const t=a;a=b;b=t}this.p[a]=b;this.n[b]+=this.n[a]}
}
const res={tests:0,totalVertices:0,maxQ:0,maxTwo:0,maxThree:0,maxShort:0,maxCompressed:0,maxSpecialSides:0,maxSpecialIndices:0,maxEstimate:0,maxQ1Generators:0,overlapTriples:0,maximumTies:0,identicalEntries:0,bestThree:null,bestShort:null,bestCompressed:null};
function test(tt){
 const [A,B,C]=tt.slice().sort((x,y)=>x[0]-y[0]); const [M,c0,c1]=C;
 const Q=lcm(lcm(A[0],B[0]),M),K=Q/M;
 res.tests++;res.totalVertices+=Q;res.maxQ=Math.max(res.maxQ,Q);
 if(B[0]===M)res.maximumTies++;
 if([A,B,C].some((x,i,t)=>t.slice(i+1).some(y=>x.join()===y.join())))res.identicalEntries++;
 // Route 1: graph BFS on individual points using residue formula only.
 const labels=new Int32Array(Q).fill(-1), queue=new Int32Array(Q);
 let maxThree=0,over=false;
 for(let a=0;a<Q;a++)if(labels[a]<0){
   let head=0,n=1;queue[0]=a;labels[a]=a;
   while(head<n){const x=queue[head++], aa=trans(A,x),bb=trans(B,x),cc=trans(C,x);
     if((aa!==x&&aa===bb)||(aa!==x&&aa===cc)||(bb!==x&&bb===cc))over=true;
     for(const y of [aa,bb,cc]){chk(y>=0&&y<Q,"L-block crossing");if(labels[y]<0){labels[y]=a;queue[n++]=y}}
   }maxThree=Math.max(maxThree,n);
 }
 if(over)res.overlapTriples++;
 if(maxThree>res.maxThree){res.maxThree=maxThree;res.bestThree=[A,B,C,Q]}
 // Route 2: A/B blocks enumerated without pointwise residue-swap formula.
 const old=new UF(Q),moves=[new Int32Array(Q).fill(-1),new Int32Array(Q).fill(-1)];
 for(const [j,[m,r,s]] of [A,B].entries())for(let t=0;t<Q;t+=m){
   const x=t+r,y=t+s;old.u(x,y);moves[j][x]=y;moves[j][y]=x;
 }
 const maxTwo=old.n.reduce((m,x)=>Math.max(m,x),0);
 chk(maxTwo<=6,"AB component bound");
 res.maxTwo=Math.max(res.maxTwo,maxTwo);
 // The short positive jump can only go from right contact to next left contact.
 const sh=new UF(K),short=new Uint8Array(K);let num1=0;
 for(const [m,r,s] of [A,B]){
   const q=m/gcd(m,M); if(q===1)num1++;
   for(let k=0;k<K;k++)if(s-r+c1-c0===M && (M*k+c1)%m===r){
     chk(q>=2&&k+1<K,"short edge crossing or q=1");
     short[k]=1;sh.u(k,k+1)
   }
 }
 res.maxQ1Generators=Math.max(res.maxQ1Generators,num1);
 const maxShort=sh.n.reduce((m,x)=>Math.max(m,x),0);chk(maxShort<=4,"short component bound");
 if(maxShort>res.maxShort){res.maxShort=maxShort;res.bestShort=[A,B,C,Q]}
 // Independent direct CRT signature ledger: 2 rails, 2 color orders, 4 directions.
 const marked=new Uint8Array(Q);
 for(const c of [c0,c1])for(let f=0;f<2;f++){
   const [mf,rf,sf]=[A,B][f],[mg,rg,sg]=[A,B][1-f];
   for(const [source,delta] of [[rf,sf-rf],[sf,rf-sf]])for(const second of [rg,sg]){
     let n=0;
     for(let k=0;k<K;k++){const x=c+k*M;
       if(x%mf===source && md(x+delta,mg)===second){marked[x]=1;n++}
     }chk(n<=1,"CRT signature not unique on Q-block")
   }
 }
 let specials=0, specialIndices=0;
 const contacts=new Map();
 for(let k=0;k<K;k++){
   let v=0;
   for(const c of [c0,c1]){
     const x=k*M+c,m0=moves[0][x],m1=moves[1][x];
     const byMoves=(m0!==-1&&moves[1][m0]!==-1)||(m1!==-1&&moves[0][m1]!==-1);
     chk(+byMoves===marked[x],"moves and CRT signature disagree");v+=marked[x];
     const u=old.f(x);
     if(!marked[x])chk(old.n[u]<=3,"unmarked contact in too-large old component")
     if(!contacts.has(u))contacts.set(u,[]);
     contacts.get(u).push([k,x]);
   }
   specials+=v;specialIndices+=+(v>0);
 }
 chk(specials<=16&&specialIndices<=16,"marked contact bound");
 res.maxSpecialSides=Math.max(res.maxSpecialSides,specials);
 res.maxSpecialIndices=Math.max(res.maxSpecialIndices,specialIndices);
 // Build exact quotient via clique on contacts of each old component; independently check each edge type.
 const qq=new UF(K),longEnds=new Uint8Array(K);
 for(const entries of contacts.values())for(let i=0;i<entries.length;i++)for(let j=i+1;j<entries.length;j++){
   const [k,x]=entries[i], [l,y]=entries[j]; if(k===l)continue;
   qq.u(k,l);
   if(moves[0][x]===y||moves[1][x]===y){
     chk(Math.abs(k-l)===1 && short[Math.min(k,l)],"one-step contact not short")
   }else{
     chk(marked[x]&&marked[y],"long edge missing double CRT signatures");longEnds[k]=1;longEnds[l]=1;
   }
 }
 const compressed=new Map();
 for(let k=0;k<K;k++){const u=qq.f(k);if(!compressed.has(u))compressed.set(u,[]);compressed.get(u).push(k)}
 for(const comp of compressed.values()){
   const shortRoots=new Set(comp.map(k=>sh.f(k)));
   if(shortRoots.size>1)
     for(const sr of shortRoots)chk(comp.some(k=>sh.f(k)===sr&&longEnds[k]),"quotient component without contact to long edge");
   chk(comp.length<=64,"compressed component bound");
   if(comp.length>res.maxCompressed){res.maxCompressed=comp.length;res.bestCompressed=[A,B,C,Q]}
 }
 // Compare representative for every board vertex, not just maxima.
 const mins=new Map(), keys=new Int32Array(Q), est=new Map();
 for(let x=0;x<Q;x++){
   const u=old.f(x),ys=contacts.get(u);
   const key=ys?Q+qq.f(ys[0][0]):u;
   keys[x]=key;if(!mins.has(key))mins.set(key,x);
 }
 for(let x=0;x<Q;x++)chk(mins.get(keys[x])===labels[x],"different exact orbit partitions");
 for(let k=0;k<K;k++)for(const c of [c0,c1]){const x=c+k*M,key=keys[x];est.set(key,(est.get(key)||0)+3+3*marked[x])}
 for(const e of est.values()){chk(e<=432,"strengthened lifting bound");res.maxEstimate=Math.max(res.maxEstimate,e)}
 chk(maxThree<=432,"explicit three-color bound")
}
function run(maxM,randomCases=0,seed=187){
 const all=[];for(let m=2;m<=maxM;m++)for(let r=0;r<m;r++)for(let s=r+1;s<m;s++)all.push([m,r,s]);
 for(let i=0;i<all.length;i++)for(let j=i;j<all.length;j++)for(let k=j;k<all.length;k++)test([all[i],all[j],all[k]]);
 const rand=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 for(let t=0;t<randomCases;t++){let a=[];for(let z=0;z<3;z++){let m=2+rand(36),r=rand(m),s=rand(m-1);if(s>=r)s++;a.push([m,Math.min(r,s),Math.max(r,s)])}test(a)}
 return {...res,library:all.length,exhaustive:(all.length*(all.length+1)*(all.length+2))/6,randomCases};
}

console.log(JSON.stringify(run(8,300),null,2));
