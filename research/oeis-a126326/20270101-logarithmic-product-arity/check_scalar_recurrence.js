// Independent checker for 0-3 nonseed subset products in Barker's A126326 prediction.
// The two streams evolve directly by the scalar cubic recurrence, not E,H,D.
const SEED=[1n,2n,5n,9n,13n,31n,35n,92n,118n,280n,516n,752n,1618n,1968n,5090n,6594n];
const K=[66,500,3591,24904,169229];
const R=Number(process.env.A126326_MAX_FACTORS??3);
if(![1,2,3,4].includes(R))throw Error("factor limit");
const FIRST=r=>349+76*r;
const BASE=[[15620n,48364n,149028n],[19556n,61552n,188140n]];
const next=(a,b,c)=>2n*c+4n*b-2n*a;
const terms=[];
for(const init of BASE){
  const w=[...init];
  for(let i=3;i<=K[R];i++)w.push(next(w[i-3],w[i-2],w[i-1]));
  terms.push(w);
}
const products=new Set([1n]);
for(const a of SEED) for(const b of Array.from(products)) products.add(a*b);
for(let i=0;i<=K[0];i++)for(const w of terms)if(products.has(w[i]))throw Error("seed collision");
const P=SEED.reduce((a,b)=>a*b,1n);
function lag(r){
  let d=0;
  while(309n**BigInt(d)*24000n<100n**BigInt(d)*12000n**BigInt(r))++d;
  let e=0;
  while(308n**BigInt(e)*12000n<=100n**BigInt(e)*P*24000n**BigInt(r))++e;
  return [d,e-1];
}
const lags=K.map((_,r)=>r?lag(r):null);
let residues=0,first=0,checks=0,divisions=0;
function tail(n, t, r, i, s, j, q) {
  const left=r-j;
  if(!left){
    if(products.has(q))throw Error("collision "+[n,t,r,i,s,j,q].join(","));
    return;
  }
  const [minLag,maxLag]=lags[r];
  const lo=Math.max(i>>1,left===1?n-s-maxLag:0);
  const hi=Math.min(n,Math.floor((n-s-minLag)/left),FIRST(r)-31*j+5*s);
  for(let k=lo;k<=hi;k++)for(let z=0;z<2;z++){
    if(2*k+z<=i||2*k+z>=2*n+t)continue;
    const b=terms[z][k];
    if(b>q||left===1&&b*P<q)continue;
    checks++;
    if(q%b===0n){divisions++;tail(n,t,r,2*k+z,s+k,j+1,q/b);}
  }
}
for(let i=0;i<=FIRST(R);i++)for(let type=0;type<2;type++){
  const b=terms[type][i];
  for(let t=0;t<2;t++){
    let [u,v,w]=BASE[t].map(z=>z%b);
    for(let n=0;n<=K[R];n++){
      if(u===0n&&2*n+t>2*i+type){
        const N=terms[t][n];
        if(N%b!==0n)throw Error("residue recursion mismatch");
        first++;
        const Q=N/b;
        for(let r=1;r<=R;r++){
          if(n>K[r]||i>FIRST(r)||n<r*i+lags[r][0]||r===1&&n-i>lags[r][1])continue;
          tail(n,t,r,2*i+type,i,1,Q);
        }
      }
      const vNew=next(u,v,w)%b;
      u=v;v=w;w=vNew<0n?vNew+b:vNew;
      residues++;
    }
  }
}
console.log(JSON.stringify({r:R,candidate_stream_residues:residues,raw_divisions:first,checks,divisions,seed_products:products.size}));
console.log("independent scalar-recurrence checker EXIT0");
