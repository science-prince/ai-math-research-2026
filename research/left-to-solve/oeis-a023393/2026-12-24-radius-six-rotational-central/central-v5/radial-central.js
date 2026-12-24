const fs=require('fs');
const N=28,B=20,U=100,S=1e6,TURN=2*S, LEN=U+1;
const raw=fs.readFileSync(process.argv[5]||"T.txt");
if(require("node:crypto").createHash("sha256").update(raw).digest("hex")!=="af84c6ba29ee7f429630c2d1fc55f0c512e908552138455e85a03b403d4b4808")throw Error("table changed");
const T=Int32Array.from(raw.toString("utf8").match(/\d+/g),Number);
const d=T[U*LEN+U];
for(let r=0;r<=84;r++)if(T[r*LEN+U]>d)throw Error('clipping needed');
const k=+process.argv[2], m=N-k, budget=+(process.argv[3]||50000), opt=+(process.argv[4]||0);
let nodes=0,reasons=new Uint32Array(6);
const table=(x,y)=>T[x*LEN+y];
const mat=new Int32Array(N*N);
const r=new Int32Array(N*N);
const a=new Int32Array(N);
const mf=new Int32Array(N*N);
function stuff(L,H,dep){
 let n=0;
 while(n++<30){
  let ch=false;
  for(let i=0;i<N;i++){
   if(i){if(L[i]<L[i-1]){L[i]=L[i-1];ch=true;} if(H[N-i-1]>H[N-i]){H[N-i-1]=H[N-i];ch=true;}}
   if(L[i]>=H[i])return 0;
  }
  if(H[0]+H[1]<2*B||H[12]<65||H[12]+H[11]<=129)return 1; // 13 centers require radius at least 1+sqrt5>3.2
  if(L[1]<2*B-H[0]){L[1]=2*B-H[0];ch=true;}
  if(L[0]<2*B-H[1]){L[0]=2*B-H[1];ch=true;}
  if(L[0]>=H[0]||L[1]>=H[1])return 1;





  let spentNow=m*d, indiv=new Int32Array(k);
  for(let i=0;i<k;i++){indiv[i]=Math.min(d,Math.max(0,2*table(L[i],U)-d));spentNow+=indiv[i];}
  if(spentNow>TURN)return 4;
  for(let i=0;i<k;i++){
    const cap=TURN-spentNow+indiv[i];
    while(H[i]>L[i]&&Math.min(d,Math.max(0,2*table(H[i]-1,U)-d))>cap){H[i]--;ch=true;}
    if(L[i]>=H[i])return 4;
  }
  const vals=new Int32Array(N);
  for(let s=2*N-3;s>0;s--){
   let l=Math.max(0,s-N+1), h=s>>1, left=TURN;
   for(let i=l;i<=h;i++){
    const j=s-i;
    const x=i===j?table(H[j],H[j]):2*Math.min(table(L[i],H[j]),table(Math.min(H[i],H[j]),H[j]));
    left-=x;vals[i]=x;
   }
   if(left<0)return 2;
   for(let i=l;i<=h;i++){
    const j=s-i,cap=left+vals[i];
    if(i===j){
     while(L[i]<H[i]&&table(L[i]+1,L[i]+1)>cap){L[i]++;ch=true;}
    }else{
     while(L[j]<H[j]&&2*Math.min(table(L[i],L[j]+1),table(Math.min(H[i],L[j]+1),L[j]+1))>cap){L[j]++;ch=true;}
     while(L[i]<H[i]&&2*Math.min(table(L[i],H[j]),table(L[i]+1,H[j]))>cap){L[i]++;ch=true;}
     while(H[i]>L[i]&&2*Math.min(table(H[i]-1,H[j]),table(H[i],H[j]))>cap){H[i]--;ch=true;}
    }
    if(L[i]>=H[i]||L[j]>=H[j])return 0;
   }
  }
  if(!ch)break;
 }
 for(let i=0;i<N;i++) for(let j=i+1;j<N;j++){
  mat[i*N+j]=Math.min(table(L[i],H[j]),table(Math.min(H[i],H[j]),H[j]));
 }
 for(let w=1;w<N;w++) for(let i=0;i+w<N;i++){
  const j=i+w, z=i*N+j;
  if(w===1)r[z]=2*mat[z];
  else if(w===2)r[z]=mat[z]+mat[z-1]+mat[z+N];
  else r[z]=r[z+N-1]+mat[z]+mat[z-1]+mat[z+N]-mat[z+N-1];
  if(H[j]-L[i]<2*B&&r[z]>TURN) return 3;
 }
 let spent=m*d;
 for(let i=0;i<k;i++){
   a[i]=Math.min(table(L[i],U),table(H[i],U));
   spent+=Math.max(0,2*a[i]-d);
 }
 if(spent>TURN)return 4;
 if(!(opt&3))return -1;
 for(let bi=0;bi<k-1;bi++){
  if(L[bi]<45&&H[bi]>L[bi]+2)continue;
  if(dep<100 && (dep%3) && (H[bi]-L[bi])>3 )continue;
  let smallest=1e9;
  for(let j=bi+1;j<k;j++)smallest=Math.min(smallest,mat[bi*N+j]);
  if(smallest===0)continue;
  const count=k-bi,np=k;
  for(let u=6;u>=1;u--){ // lambda = floor(u d/6), bounded below d
   const ell=Math.floor(u*d/6);
   let total=2*ell*m;
   for(let i=bi;i<k;i++)for(let j=i+1;j<k;j++){
     const M=mat[i*N+j], A=a[i]+a[j];
     let q=Math.min(m,Math.max(1,Math.floor((M-A)/d)+1));
     let v=Math.min(M,Math.max(M,A+(q-1)*d)-ell*q);
     if(q<m) v=Math.min(v,Math.max(M,A+q*d)-ell*(q+1));
     mf[i*N+j]=mf[j*N+i]=v;
   }
   for(let i=bi;i<k;i++){
    let f=1e9, g=1e9;
    for(let j=bi;j<k;j++) if(i!==j){const w=mf[i*N+j];if(w<=f){g=f;f=w;}else if(w<g)g=w;}
    total+=count===2?2*f:f+g;
   }
   if(total>2*TURN)return 5;
  }
 }
 return -1;
}


const casc={8:[79,77,74,72,67,64],9:[77,74,72,67,64],10:[75,72,68,64],11:[73,68,64],12:[69,64],13:[64]};
const capMin=+process.argv[6]||0, maxMillis=+(process.argv[7]||25000);
const l=Int32Array.from({length:N},(_,i)=>i>=k?99:(i===0?0:Math.max(20,40-capMin)));
const h=Int32Array.from({length:N},(_,i)=>i>=k?100:84);
h[0]=Math.min(h[0],capMin+1);
for(const [ix,b] of (casc[m]||[]).entries())l[k-1-ix]=b;
let complete=true,first=null;
const start=Date.now();
function explore(L,H,dep){
 if(nodes>=budget||first!==null||(nodes%500===0&&Date.now()-start>maxMillis)){complete=false;return;}
 nodes++;
 const r=stuff(L,H,dep);
 if(r>=0){reasons[r]++;return;}
 let index=-1,w=1;
 for(let j=0;j<k;j++){const i=opt&1?k-1-j:j;if(H[i]-L[i]>w){w=H[i]-L[i];index=i;}}
 if(index<0){first=[...L];complete=false;return;}
 const pivot=(L[index]+H[index])>>1,a=L.slice(),b=H.slice();
 a[index]=pivot;b[index]=pivot;
 explore(a,H.slice(),dep+1);
 explore(L,b,dep+1);
}
explore(l,h,0);
console.log(JSON.stringify({k,m,capMin,complete,nodes,first,reasons:[...reasons],elapsed:Date.now()-start}));
if(!complete)process.exitCode=2;

