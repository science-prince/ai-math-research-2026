"use strict";
function prime(n){for(let d=2;d*d<=n;++d)if(n%d===0)return false;return n>=2;}
const primes=Array.from({length:1010},(_,i)=>i).filter(prime);
const table=[], ends=[];
let qdb=0,hits=0,positive=0,checked=0,missCount=0,oneCount=0;
for(const q of primes){
 if(q===2)continue;
 const inv=[];
 for(let x=1;x<q;x++)for(let y=1;y<q;y++)if(x*y%q===1){inv[x]=y;break;}
 for(let B=1;B<q;B++){
  let peak=0;
  for(let D=1;D<=q-2;D++){
   peak=Math.max(peak,B*inv[D]%q);
   const H=Math.min(D,q-1-D);
   const exp=(H===1&&B===1)||(H===2&&B===2)||(q===7&&H===3&&B===2)||(q===11&&H===5&&B===4);
   if((peak<=D)!==exp)throw Error([q,D,B,peak,exp]);
   ++qdb;
   if(exp){++hits;if(H>=3&&D===H)table.push([q,H,B]);}
  }
 }
 if(q>127)continue;
 for(const p of primes){
  if(p>=q)break;
  if(p<13)continue;
  for(let P=1;P<q;P++){
   let all=true;
   const B=(q-p)*inv[P]%q;
   for(let k=1;k<p;k++){
    let i=0;
    while(i<p&&(p+i*P*k)%q!==0)++i;
    const s=(q-B)*inv[k]%q;
    if((i===p)!==(s<=q-p))throw Error([p,q,P,k,i,s]);
    ++checked;
    if(i===p){++missCount;all=false;}
   }
   const exp=q===p+2&&P===1;
   if(all!==exp)throw Error([p,q,P,all,exp]);
   ++oneCount;
   if(all){++positive;ends.push([p,q,P]);}
  }
 }
}
console.log(JSON.stringify({qdb,hits,table,oneCount,positive,ends,checked,missCount},null,2));
