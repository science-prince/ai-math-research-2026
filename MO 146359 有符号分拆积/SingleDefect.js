
const cert = [{"family":"odd parts only","N":28,"counts":[1,1,1,2,2,4,4,8,4,4,2,2,2,3,3,3,2,3,3,3,2,2,2,4,2,1,1,1,0],"deepest":27,"example":[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],"visits":72},{"family":"all binary digit-multiplicative signs","N":76,"counts":[1,1,1,2,4,6,12,16,16,13,13,8,15,18,32,20,39,41,68,37,70,37,34,39,75,37,35,18,18,18,16,11,21,25,22,32,52,72,90,114,77,83,50,53,71,31,21,12,17,15,12,10,19,25,43,22,40,15,13,7,13,10,8,11,11,7,7,4,7,9,7,4,8,8,2,1,0],"deepest":75,"example":[1,1,0,2,0,1,1,2,1,1,0,2,0,1,1,3,1,1,0,2,0,1,1,2,1,1,0,2,0,1,1,4,1,1,0,2,0,1,1,2,1,1,0,2,0,1,1,3,1,1,0,2,0,1,1,2,1,1,0,2,0,1,1,4,1,1,0,1,0,0,1,1,0,0,0],"visits":1952}];
const check=(ok,s)=>{if(!ok)throw Error(s);};
function valuation2(n){let j=0;while(n%2===0){n/=2;j++;}return j;}
function choose(n,k){let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-j+1)/BigInt(j);return a;}
const Q=cert[1].example.concat(0),N=76,force=new Set([4,8,64]);
const slot=(k,j)=>{
 const n=k*2**j,a=valuation2(n),q=Q[n-1];
 if(force.has(n)){
   check(q>=1&&q<=a,"forced plus must be free");
   return j===a||j<q-1;
 }
 return j<q;
};
const epsilon=(k,m)=>{
 let e=1n;for(let j=0;m>>j;j++)if((m>>j)&1)e*=slot(k,j)?1n:-1n;
 return e;
};
check(epsilon(1,76)===1n,"required pre-defect variable is not positive");
function product(withDefect){
 let P=Array(N+1).fill(0n);P[0]=1n;
 for(let k=1;k<=N;k++){
   const G=Array(N+1).fill(0n);
   for(let n=0;n<=N;n++)if(P[n])for(let m=0;n+k*m<=N;m++){
     const ec=withDefect&&k===1&&m===76?-1n:epsilon(k,m);
     G[n+k*m]+=ec*P[n];
   }
   P=G;
 }
 return P;
}
const A=product(false),B=product(true);
check(A.slice(0,76).every((x,i)=>x===B[i]&&x>=-1n&&x<=1n),"changed earlier coefficient");
check(A[76]===3n&&B[76]===1n,"wrong crossing value");
const c=Array(29).fill(0n);c[0]=1n;
for(let n=1;n<=27;n+=2)for(let k=28;k>=n;k--)c[k]+=(cert[0].example[n-1]?1n:-1n)*c[k-n];
check(c[28]!==0n,"odd depth below claimed cutoff");
const ways=Q.slice(0,75).reduce((s,q,n)=>s*choose(valuation2(n+1)+1,q),2n);
globalThis.verified={forcingPlusAtDegrees:[4,8,64],defectPart:1,defectMultiplicity:76,
 originalThrough76:A.map(Number),oneDefectThrough76:B.map(Number),oddUnchangeableDegree28:Number(c[28]),
 binaryAssignmentsThrough75:ways.toString()};

if(typeof console!=="undefined")console.log(JSON.stringify(globalThis.verified,null,2));
