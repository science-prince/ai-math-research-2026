// Independent arithmetic audit for the exact V5 MSE1595838 finite-window proposal.
// Run with: node reread-coverage-v5.mjs candidate-v5.lean
// Replays the four unmodified gates and packed witness data. This does not replace Lean.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
const raw=readFileSync(process.argv[2]);
const pinned="c3fbe7e72560fad6df60855cfbe4be83bee149e5450343f259992efa786b9495";
if(createHash("sha256").update(raw).digest("hex")!==pinned)throw Error("requires exact V5 bytes");
const s=raw.toString("utf8");
const nums=t=>t.slice(1,-1).split(",").filter(x=>x.trim()).map(Number);
const rows=[...s.matchAll(/^private def cutRow(\d+) : Row := ⟨(\d+),(\d+),(true|false),(\[[^\]]*\]),(\[[^\]]*\])⟩$/gm)].map(x=>{
  if(+x[1]!==+x[2])throw Error("wrong row label");
  const n=+x[2],cut=+x[3],m=n+(x[4]==="true"?1:0);
  return {n,cut,m,lower:nums(x[5]),upper:nums(x[6])};
});
const meta={packetToRow:[...s.matchAll(/^private def p(\d+) : Packet := packet \[([^\]]*)\]/gm)].map(x=>({p:+x[1],index:[...x[2].matchAll(/\bcutRow(\d+)\b/g)].map(y=>+y[1])}))};
if(rows.length!==110||meta.packetToRow.length!==40)throw Error("wrong tuple or packet count");
const fibPair=n=>{if(!n)return [0n,1n];const[a,b]=fibPair(n>>1),c=a*(2n*b-a),d=a*a+b*b;return n&1?[d,c+d]:[c,d]};
const remaining=(F,L)=>{let C=F;for(const x of L){const p=BigInt(x);for(let k=0;k<64&&C%p===0n;k++)C/=p}return C};
const bgcd=(a,b)=>{while(b){const t=a%b;a=b;b=t}return a};
const prime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
const P=Array.from({length:1000},(_,i)=>i+2).filter(prime);
const prod=(a,k=0)=>a.reduce((p,q)=>p*BigInt(q-k),1n);
const q1001=BigInt(s.match(/def q1001 : Nat := (\d+)/)[1]);
const S0=s.slice(s.indexOf("def smooth1001Entries :"),s.indexOf("def smooth1001 :"));
const S1=[...S0.matchAll(/\((\d+),\[([0-9,]*)\]\)/g)].map(x=>[+x[1],x[2].split(",").filter(Boolean).map(Number)]), smooth=new Set(S1.map(x=>x[0]));
for(const [n,d] of S1)if(prod(d)!==fibPair(n)[0]||!d.every(p=>P.includes(p)))throw Error("wrong smooth "+n);
const fs=[0n,1n];for(let i=2;i<13378;i++)fs.push(fs[i-1]+fs[i-2]);
const Ls=Array.from({length:13378},()=>[]);
for(const p of P){
 let a=0,b=1;for(let m=0;m<Ls.length;m++){if(!a)Ls[m].push(p);[a,b]=[b,(a+b)%p]}
}
const before=(a,s,x)=>a>x?0:Math.floor((x-a)/s)+1;
const divs=m=>{let d=[];for(let k=1;k*k<=m;k++)if(m%k===0){d.push(k);if(k*k!==m)d.push(m/k)}return d.filter(x=>!smooth.has(x)).sort((a,b)=>a-b)};
const inv=(a,p)=>{for(let k=1;k<p;k++)if(a*k%p===1)return k;throw Error("bad inv")};
const recipes=new Map,ds=new Map,budgets=new Map;
function recipe(a,s,W){
 const key=[a,s,W].join(",");if(recipes.has(key))return recipes.get(key);
 let r=[[1,0,1]];
 for(const p of [2,3,5,7,11,13])if(W%p===0){
   if(s%p===0){if(a%p===0){r=[];break}continue;}
   const bad=(p-a%p)*inv(s%p,p)%p;
   r=r.concat(r.map(([d,j,e])=>[d*p,j+d*((bad-j%p+p)*inv(d%p,p)%p),-e]));
 }
 recipes.set(key,r);return r;
}
function count(a,s,W,x){
 const h=before(a,s,x)-1,l=before(a,s,1001)-1;
 return recipe(a,s,W).reduce((sum,[d,r,e])=>sum+e*(before(r,d,h)-before(r,d,l)),0);
}
const cap=(n,den=996)=>Math.floor(100*Math.floor(7*n/10)/den);
function bound(m,W,x){
 if(!ds.has(m)){const d=divs(m);ds.set(m,d.map((r,i)=>[r,!d.slice(0,i).some(q=>r%q===0)]))}
 let a=0,b=0;
 for(const [r,min] of ds.get(m)){
   const step=(m%2?4:r%2?2:1)*r, neg=m%2?2*r-1:step-1;
   const n=count(1,step,W,x)+count(neg,step,W,x);
   a+=Math.min(n,cap(r));if(min)b+=n;
 }
 return Math.min(a,b,cap(m));
}
function budget(m,W,k){
 const key=[m,W,k].join(",");if(budgets.has(key))return budgets.get(key);
 let v=cap(m),x=1001;
 for(let i=k-1;i>=0;i--){x*=2;v+=2**i*bound(m,W,x)}
 budgets.set(key,v);return v;
}
function scaled(forward,L,U){return [BigInt(forward?1000000:1618034)*prod(U,1)*prod(L), BigInt(forward?1618033:1000000)*prod(L,1)*prod(U)]}
function base(m,B,u,l){
 const g=m%2?4:2, c=cap(m,(BigInt(B+1)**100n).toString(2).length-1);
 return [BigInt(B+g*c)*u**BigInt(g),BigInt(B)*l**BigInt(g)];
}
function better(M,x,left,right){return !M||(right-left)*M.right<(M.right-M.left)*right?{...x,left,right}:M}
let residualMin=null,fastMin=null;
for(const r of rows){
 const B=r.cut,f=r.m===r.n+1,m=r.m,k=f?r.n:r.n+1,L=r.lower,U=r.upper;
 if(r.n<4501||r.n>31504||B<1001||B%4!==1)throw Error("row bounds "+r.n);
 for(const [nn,X] of [[m,L],[k,U]])if(new Set(X).size!==X.length||!X.every(p=>p<=B&&prime(p)&&fs[nn]%BigInt(p)===0n))throw Error("wrong prime data "+r.n);
 if(bgcd(remaining(fs[m],L),q1001)!==1n)throw Error("wrong strip "+r.n);
 const [li,ri]=base(m,B,...scaled(f,L,U));if(li>=ri)throw Error("residual gap "+r.n);
 residualMin=better(residualMin,{n:r.n},li,ri);
}
let i=4501,blocks=0,countBase=0,countWheel=0,Wcount={},residuals=new Set;
for(const q of s.matchAll(/^private theorem c(\d+) : Claim (\d+) (\d+) :=\n  leaf (\d+) (\d+) (\d+) (.+?) \(by decide\)/gm)) {
 const [a,b,c,z,width]=q.slice(1,6).map(Number);let packed=BigInt(q[6]),tag=q[7];
 if(a!==i||b!==i||z!==i||c!==i+width-1)throw Error("scope "+i);blocks++;
 const pk=[...tag.matchAll(/\bp(\d+)\b/g)].map(x=>+x[1]); const permitted=meta.packetToRow.filter(x=>pk.includes(x.p)).flatMap(x=>x.index);
 for(let j=0;j<width;j++){
   const r=Number(packed%256n);packed/=256n;
   const n=i+j;
   if(r===255){if(!permitted.includes(n))throw Error("missing marker "+n+" "+tag);residuals.add(n);continue}
   const f=r<2?r===0:(r-2)%2===0,m=f?n+1:n,k=f?n:n+1;
   if(!Ls[m].every(p=>fs[m]%BigInt(p)===0n)||!Ls[k].every(p=>fs[k]%BigInt(p)===0n))throw Error("small prime replay");
   const [u,l]=scaled(f,Ls[m],Ls[k]);
   let li,ri;
   if(r<2){[li,ri]=base(m,1001,u,l);countBase++}
   else{
     const z=r-2,W=[1,30,210,2310,30030][Math.floor(z/32)],k=Math.floor((z%32)/2)+1;
     if(!W)throw Error("unknown wheel");
     const Q=1001n*(2n**BigInt(k)), B=BigInt(budget(m,W,k));
     [li,ri]=[Q*u+B*l,Q*l];countWheel++;Wcount[W]=(Wcount[W]??0)+1;
   }
   if(li>=ri)throw Error("packed route gap "+n+" "+r+" "+li+" "+ri);
   fastMin=better(fastMin,{n,route:r},li,ri);
 }
 if(packed)throw Error("excess route bytes");
 i+=width;
}
if(i!==13365||blocks!==277||residuals.size!==108||countBase+countWheel+residuals.size!==8864)throw Error("coverage mismatch "+[i,blocks,residuals.size,countBase,countWheel]);
const summ=({left,right,...other})=>({...other,slackFloor18:((right-left)*10n**18n/right).toString()});
const out={coverage:[4501,13364],blocks,compared:8864,baselineRoutes:countBase,wheelRoutes:countWheel,wheelCounts:Wcount,denserExactResiduals:residuals.size,allFourOtherGatesPassRows:rows.length,outsideMetadata:rows.filter(r=>!residuals.has(r.n)).map(r=>r.n),smoothFactored:S1.length,smallPrimeSupport:P.length,coprimeAPInclusionExclusionRecipes:recipes.size,dyadicBudgets:budgets.size,minimumOther:summ(fastMin),minimumResidual:summ(residualMin),failures:0};
console.log(JSON.stringify(out,null,2));
