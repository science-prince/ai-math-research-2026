// Exact arithmetic illustrations of the aligned prime-power gaps.
// This does not test the finite-tail hypothesis or prove relative density.
const ck=(b,s)=>{if(!b)throw Error(s)};
function audit(P,K){
 const primes=P.map(BigInt),front=primes.map(()=>1n),k0=[],examples=[];
 let X=1n,checked=0,largestSampledGap=0,previous=-1;
 for(let k=0;k<=K;k++,X*=2n){
   // Find the first pure power >=Y=20X/21.
   for(let i=0;i<P.length;i++)while(21n*front[i]<20n*X)front[i]*=primes[i];
   if(k<10||front.some(a=>20n*a>21n*X))continue;
   k0.push(k);if(previous>=0)largestSampledGap=Math.max(largestSampledGap,k-previous);previous=k;
   const below=front.map((a,i)=>a/primes[i]);
   if(examples.length<4)examples.push({k,alignedExponents:front.map((a,i)=>{let v=0;while(a>1n){a/=primes[i];v++}return v})});
   for(let i=0;i<P.length;i++){
     ck(21n*front[i]>=20n*X&&20n*front[i]<=21n*X,"bad exact aligned bounds");
     ck(21n*below[i]<20n*X,"wrong immediately previous same-base power");
     // below[i] + Y/4 < Y is equivalent to 4*21*below[i] < 3*20*X.
     ck(84n*below[i]<60n*X,"one pure + a small mixed term can cross");
     for(let j=i+1;j<P.length;j++){
       ck(21n*(below[i]+below[j])<20n*X,"two distinct pure bases can cross");checked++;
     }
   }
 }
 return {P,exponentsSearched:[10,K],alignedCount:k0.length,largestSampledGap,exactDistinctBaseSumChecks:checked,firstAlignedExponents:k0.slice(0,8),examples};
}
function run(){return [[2,3],[2,3,5],[2,3,5,7],[2,3,7,11]].map(P=>audit(P,8192))}

console.log(JSON.stringify(run(),null,2));
