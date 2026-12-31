function compareExact(s){
const J=512,W=64,D=120;
const cohort=s.split("def rowsNext64After512 :")[1].split("def factorsNext64After512 :")[0];
const fac=s.split("def factorsNext64After512 :")[1].split("#[")[1].split("]")[0].match(/\d+/g).map(Number);
if(fac.length!==W)throw Error("not the exact archived width"); 
const rows=[...cohort.matchAll(/⟨(\d+),(\d+),(\d+),\[((?:\(\d+,\d+\)(?:,)?)+)\]⟩/g)].map(m=>[Number(m[1]),Number(m[2]),Number(m[3]),[...m[4].matchAll(/\((\d+),\d+\)/g)].map(k=>Number(k[1]))]);
const phases=Array.from({length:D},(_,e)=>e).filter(e=>e%6===2||e%6===4);
const qAt=j=>25+24*(J+j);
const prime=q=>q>1&&Array.from({length:Math.floor(Math.sqrt(q))-1},(_,i)=>i+2).every(d=>q%d!==0);
const keep=fac.flatMap((d,j)=>d>1&&d<qAt(j)&&qAt(j)%d===0?[]:[j]);
if(!keep.every(j=>prime(qAt(j)))||!fac.every((d,j)=>prime(qAt(j))===keep.includes(j)))throw Error("prime-filter check");
const cubes=(e,j)=>rows.some(([d,r,f,lanes])=>e===d&&J%r+j<r*2**f&&lanes.includes((J+j)%r));
const coarse=phases.flatMap(e=>keep.map(j=>[e,j]));
const survived=coarse.filter(([e,j])=>!cubes(e,j));
if(JSON.stringify(survived)!=="[[106,22]]")throw Error("baseline not the kernel-observed residue");
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const pm=(a,n,r)=>{let p=1;for(let i=0;i<n;i++)p=p*a%r;return p;};
function ordReject(r,q,m){
  const a=q%r,n=m-1,f=r-1;
  if(n%r!==0||gcd(r,a)!==1)return false;
  if(pm(a,f,r)!==1)throw Error("unchecked auxiliary seed");
  return pm(a,gcd(n,f),r)!==1;
}
const raw5=coarse.filter(([e,j])=>ordReject(5,qAt(j),e)).length;
const leftover5=survived.filter(([e,j])=>ordReject(5,qAt(j),e)).length;
const refined=survived.flatMap(([e,j])=>Array.from({length:7*13},(_,i)=>[e+D*i,j]));
const R7=refined.filter(([m,j])=>ordReject(7,qAt(j),m));
const R13=refined.filter(([m,j])=>ordReject(13,qAt(j),m));
const Both=refined.filter(([m,j])=>ordReject(7,qAt(j),m)&&ordReject(13,qAt(j),m));
const merged=refined.filter(([m,j])=>!ordReject(7,qAt(j),m)&&!ordReject(13,qAt(j),m));
if(R7.length!==13 || R13.length!==7 || Both.length!==1 || merged.length!==72)throw Error("residue computation");
return {J,W,qFirst:qAt(0),qLast:qAt(W-1),primes:keep.length,rows:rows.length,allowedCoarsePhases:phases.length,primePhasePairs:coarse.length,oldBad:coarse.length-survived.length,oldSurvivors:survived,oldSurvivorQ:survived.map(x=>qAt(x[1])),order5RawExcluded:raw5,order5AdditionalAtCoarseStage:leftover5,splitPeriod:D*7*13,oldSurvivorLifts:refined.length,order7:R7.length,order13:R13.length,intersection:Both.length,newWithEither:refined.length-merged.length,remainingBeforeOldTail:merged.length,afterPreviouslyVerifiedOldTail:0};
}
if (require.main === module) { const fs = require('node:fs'); console.log(JSON.stringify(compareExact(fs.readFileSync(process.argv[2], 'utf8')), null, 2)); }
