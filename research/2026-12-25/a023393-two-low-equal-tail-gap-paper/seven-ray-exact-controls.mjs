// Exact integer controls of V613 formulas, Node 18+, no dependencies.
const pos = x => Math.max(0, x);
const fixtures = [
  {id:"rigid-high-host-fails", P:14, mins:[2,2,2,2,2], A:[0,4,4,4,4], B:[0,4,4,4,4], C:6},
  {id:"same-high-host-tight", P:13, mins:[2,2,2,2,2], A:[0,3,3,3,3], B:[0,3,3,3,3], C:2},
  {id:"asymmetric-margins", P:15, mins:[1,2,2,2,1], A:[1,3,3,3,3], B:[0,2,2,2,2], C:4},
  {id:"distinct-required", P:11, mins:[2,2,2,2,2], A:[0,1,1,1,1], B:[0,1,1,1,1], C:5}
];

function gapsAll(mins, P) {
  const total = mins.reduce((x,y)=>x+y,0);
  if (total>P) return [];
  function distribute(i, left, row, rows) {
    if (i===mins.length-1) { rows.push([...row,mins[i]+left]); return; }
    for (let d=0;d<=left;++d) distribute(i+1,left-d,[...row,mins[i]+d],rows);
  }
  const rows=[];
  distribute(0,P-total,[],rows);
  return rows;
}
function slots(k) {
  const out=[];
  for(let i=0;i<k;++i)for(let j=0;j<k;++j)
    if(i===j)out.push([i,j,"ab"],[i,j,"ba"]);
    else out.push([i,j,"distinct"]);
  return out;
}
function formula(f, i, j, order) {
  const k=f.mins.length,next=t=>(t+1)%k;
  const aL=f.A[i],aR=f.A[next(i)],bL=f.B[j],bR=f.B[next(j)];
  if(i===j){
    const all=f.mins.reduce((x,y)=>x+y,0);
    const x=order==="ab"?aL+bR:bL+aR;
    const y=order==="ab"?bL+aR:aL+bR;
    return all-f.mins[i]+Math.max(f.mins[i],aL+aR,bL+bR,x+f.C,y+f.C-f.P);
  }
  let p=0,q=0;
  for(let d=next(i);d!==j;d=next(d))p+=f.mins[d];
  for(let d=next(j);d!==i;d=next(d))q+=f.mins[d];
  const d1=aR+p+bL,d2=bR+q+aL;
  return d1+d2+Math.max(pos(f.mins[i]-aL-aR)+pos(f.mins[j]-bL-bR),pos(f.C-d1)+pos(f.C-d2));
}
function exhaustive(f, rows, i, j, order) {
  const k=f.mins.length,next=t=>(t+1)%k;
  for(const g of rows) {
    const offsets=[];
    let accum=0;
    for(const x of g){offsets.push(accum);accum+=x;}
    for(let x=0;x<=g[i];++x)for(let y=0;y<=g[j];++y){
      if(x<f.A[i]||g[i]-x<f.A[next(i)]||y<f.B[j]||g[j]-y<f.B[next(j)])continue;
      if(i===j&&((order==="ab"&&x>y)||(order==="ba"&&x<y)))continue;
      const a=offsets[i]+x,b=offsets[j]+y;
      const d=((b-a)%f.P+f.P)%f.P, distance=Math.min(d,f.P-d);
      if(distance>=f.C)return {gaps:g,x,y,phaseA:a,phaseB:b,distance};
    }
  }
  return null;
}
const results=fixtures.map(f=>{
  const rows=gapsAll(f.mins,f.P), outputs=slots(f.mins.length).map(([i,j,order])=>{
    const budget=formula(f,i,j,order), witness=exhaustive(f,rows,i,j,order);
    if((budget<=f.P)!==(witness!==null))throw Error("gap formula/exhaustive disagreement");
    return {i,j,order,budget,witness};
  });
  const pass=outputs.filter(x=>x.witness!==null);
  return {id:f.id,phaseTicks:f.P,gapDistributions:rows.length,placementCount:outputs.length,
    minBudget:Math.min(...outputs.map(x=>x.budget)),feasiblePlacements:pass.length,
    feasibleSame:pass.filter(x=>x.order!=="distinct").length,firstWitness:pass[0]??null};
});
const sharp=[16n,18n,20n].map(H=>({seventhRadiusSquared:String(H),margin:String((H-2n)*(H-18n)),
  passes:(H-2n)*(H-18n)>=0n}));
if(results[0].feasiblePlacements!==0||results[1].minBudget!==13||results[1].feasibleSame===0||
   results[3].feasibleSame!==0||results[3].feasiblePlacements===0||
   sharp.map(r=>r.margin).join(",")!=="-28,0,36")throw Error("incorrect control "+JSON.stringify(results));
console.log(JSON.stringify({scope:"exact finite controls only; not Lean, an atlas benchmark, or an original solution",
  fixtureCount:fixtures.length,results,sharp},null,2));
