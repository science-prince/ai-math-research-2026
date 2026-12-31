/* Exact ordinary divisibility audit of a CRT-selected subfamily; Node.js >=18. */
"use strict";
const started=Date.now(),need=(v,s)=>{if(!v)throw new Error(s);};
function floorTransfer(p,s,A,delta,positiveOffset=true){
 const scale=p**s,d=positiveOffset?scale*(delta||p):0;
 let B=1;while(B<=d)B*=2;
 let t=0;while((A+p*t)%B!==0)t++;
 const c1=scale*(A+p*t), stop=(p**(s+2)-p)/(p-1);
 need(B>d&&c1%B===0&&c1/scale%p===A&&d/scale%p===delta,"CRT mismatch");
 let M=1n;
 for(let n=1;n<=stop;n++)M*=BigInt(n);
 let x=BigInt(c1)%M, failure=null;
 for(let n=1;n<=stop;n++){
  const z=BigInt(n), factor=(x*(x+BigInt(d)))%M;
  if(factor%z){
   let odd=n,two=1;while(odd%2===0){odd/=2;two*=2;}
   const r=factor%z;
   need(r%BigInt(two)===0n&&r%BigInt(odd)!==0n,"not an odd-part obstruction");
   failure={update:n,term:n+1,oddPart:odd,powerOfTwoPart:two,remainder:r.toString()};
   break;
  }
  M/=z;x=(x+factor/z)%M;
 }
 need(failure!==null,"missing an ordinary failure within the p-specific bound");
 return {p,s,A,delta,d,c1,dyadicDivisor:B,primeSpecificBound:stop,failure};
}
const selections=[];
for(let s=0;s<=2;s++){
 selections.push(floorTransfer(7,s,2,0,false));
 selections.push(floorTransfer(7,s,4,0,true));
 selections.push(floorTransfer(7,s,5,3,true));
 selections.push(floorTransfer(7,s,1,4,true));
 selections.push(floorTransfer(11,s,1,0,false));
 selections.push(floorTransfer(11,s,9,0,true));
}
const result={cases:selections.length,details:selections,milliseconds:Date.now()-started};
globalThis.auditLine=JSON.stringify(result,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
