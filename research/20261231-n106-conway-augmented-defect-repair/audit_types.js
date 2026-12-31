// Direct independent case check for the 7-deficient extension, not SRG search.
"use strict";
const assert=require("node:assert/strict");
function sets(A) {
  if(!A.length) return [[]];
  const [a,...tail]=A, f=sets(tail);
  return f.concat(f.map(x=>[a,...x]));
}
const same=(a,b)=>a.length===b.length&&a.every(x=>b.includes(x));
for(const k of [1,2,3]){
  const V=Array.from({length:k},(_,i)=>i),L=sets(V).slice(1);
  for(const h of [null,...V]) {
    const E=t=>1+(t===h),wt=T=>T.reduce((n,t)=>n+E(t),0);
    const bad=[];
    let total=0,reduced=0,doubles=0,mixed=0;
    for(const F of sets(L)) {
      if(!V.every(t=>F.some(T=>T.includes(t)))) continue;
      total++;
      if(F.some(T=>same(T,V))) continue;
      if(F.some(T=>T.length===1&&E(T[0])===1)) {
        assert(2+Math.max(...F.map(wt))<14-2*k);
        continue;
      }
      reduced++;
      assert.equal(k,3);
      if(h===null){
        doubles++;
        assert(F.every(T=>T.length===2));
        for(const T of F) {
          assert(F.every(A=>T.some(x=>A.includes(x))));
          const missing=V.find(x=>!T.includes(x));
          assert(2*E(missing)+wt(T)<8);
        }
      } else {
        const exceptionType=[h], remaining=V.filter(x=>x!==h);
        const avoidsH=F.some(T=>same(T,remaining));
        if(F.some(T=>T.length===2&&T.includes(h))){
          for(const T of F.filter(T=>T.length===2&&T.includes(h))) {
            assert(F.every(A=>T.some(x=>A.includes(x))));
            const missing=V.find(x=>!T.includes(x));
            assert(2*E(missing)+wt(T)<8);
          }
        } else {
          mixed++;
          assert(avoidsH&&F.some(T=>same(T,exceptionType))&&F.length===2);
          // The double type shares two labels with itself, so any P-neighbor
          // of that type can only be the exceptional singleton.
          assert(2*E(h)+wt(remaining)<8);
        }
      }
    }
    console.log(JSON.stringify({k,h,total,reduced,doubles,mixed}));
  }
}
console.log("Direct type case-split audit passed.");
