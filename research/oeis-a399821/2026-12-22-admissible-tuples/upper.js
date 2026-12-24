
// Standalone exact upper verifier. Use: node upper.js [throughPrime=59] [upperBound=4800]
const cap=Number(process.argv[2] || 59), U=Number(process.argv[3] || 4800);
const d=12;
const base=[3,5,7,11,13,17], m=base.reduce((x,y)=>x*y,1);
const good=new Uint8Array(m).fill(1);
for(const q of base) for(let x=0;x<m;x+=q)good[x]=0;
const S=[];for(let x=0;x<m;x++)if(good[x])S.push(x);
const cuts=[];
for(let i=0;i<S.length;i++)if(S[(i+1)%S.length]+(i+1===S.length?m:0)-S[i]>d)cuts.push(i);
const twin=S.concat(S.map(x=>x+m));
const roots=cuts.map((c,i)=>twin.slice(c+1,(cuts[i+1]??(cuts[0]+S.length))+1));
const primes=[];for(let p=19;p<=cap;p+=2){let yes=true;for(let q=3;q*q<=p;q+=2)if(p%q===0){yes=false;break}if(yes)primes.push(p);}
const depth=new Int32Array(primes.length+1), segments=new Int32Array(primes.length);
function profile(a,p,target,cutGap=d){
 const count=new Int32Array(p), start=new Int32Array(p), seenAtCut=new Int32Array(p);
 const byResidue=Array.from({length:p},()=>[]);
 for(let i=0;i<a.length;i++){
  const r=a[i]%p;
  // Since p > cutGap, no two adjacent points have residue r.
  if (i>0 && i+1<a.length && a[i+1]-a[i-1]>cutGap){
   const n=i-start[r]-count[r]+seenAtCut[r];
   if(n>=target)byResidue[r].push([start[r], i, n]);
   start[r]=i+1;seenAtCut[r]=count[r]+1;
  }
  count[r]++;
 }
 for(let r=0;r<p;r++){
  const n=a.length-start[r]-count[r]+seenAtCut[r];
  if(n>=target)byResidue[r].push([start[r], a.length, n]);
 }
 return [count,byResidue];
}
function explicit(a,p,r,gap){
 const kept=a.filter(x=>x%p!==r), out=[];
 for(let i=0,b=0;i<=kept.length;i++){
  if(i===kept.length||(i>0&&kept[i]-kept[i-1]>gap)){
   if(i>b)out.push(kept.slice(b,i));b=i
  }
 }
 return out;
}
// Cross-check full profile rows against direct filtered lists.
let state=987, comparisons=0;
function rnd(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;}
for(let k=0;k<150;k++){
 const gap=1+rnd(12), p=[13,17,19,23,29][rnd(5)], a=[rnd(50)];
 for(let j=1;j<32+rnd(38);j++)a.push(a.at(-1)+1+rnd(gap));
 const [freq,b]=profile(a,p,1,gap);
 for(let r=0;r<p;r++){
  const c=b[r].map(([i,j,n])=>{const t=a.slice(i,j).filter(x=>x%p!==r);if(t.length!==n)throw Error("wrong length");return t;});
  if(JSON.stringify(c)!==JSON.stringify(explicit(a,p,r,gap)))throw Error("wrong fragments");
  comparisons++;
 }
}
const visit=(a,k)=>{
 depth[k]++;
 if(a.length<=U) return false;
 if(k===primes.length)return true;
 const p=primes[k], [freq,opts]=profile(a,p,U+1);
 if(freq.includes(0))return visit(a,k+1);
 for(let r=0;r<p;r++)for(const [i,j,n] of opts[r]){
  const b=a.slice(i,j).filter(x=>x%p!==r);
  if(b.length!==n)throw Error("inconsistent retained length");
  segments[k]++;
  if(visit(b,k+1))return true;
 }
 return false;
};
const crosses=roots.some(a=>visit(a,0));
console.log(JSON.stringify({cap,U,wheel:m,residues:S.length,roots:roots.map(x=>x.length).sort((a,b)=>b-a),comparisons,depth:[...depth],segments:[...segments],hasOversizedBranch:crosses}));
if(crosses)process.exitCode=1;
