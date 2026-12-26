
function factor(n) {
  const f = [];
  for (let r = 2; r*r <= n; r += (r === 2 ? 1 : 2)) {
    if (n%r) continue;
    let k=0;
    do {n/=r;k++;} while (n%r===0);
    f.push([r,k]);
  }
  if(n>1) f.push([n,1]);
  return f;
}
function ord(a,q) {
  let z=1;
  for(let i=1;i<q;i++) {z=z*(a%q)%q;if(z===1) return i;}
  throw Error("invalid order fixture");
}
function check(ok,label) {if(!ok)throw Error(String(label));}
function fixtures() {
 const expected = [
   [5,2,[2,3,13],[2,313]],
   [17,2,[2,3,5,29],[2,41761]],
   [5,3,[2,3,7,31],[2,13,601]],
   [17,3,[2,3,7,13,307],[2,5,29,83233]],
   [5,4,[2,3,13,313],[2,17,11489]],
   [17,4,[2,3,5,29,41761],[2,18913,184417]]
 ];
 const rec=[];
 for(const [r,b,mi,pl] of expected) {
   const n=r**(2*b);
   const fm=factor(n-1),fp=factor(n+1);
   check(JSON.stringify(fm.map(x=>x[0]))===JSON.stringify(mi),[r,b,"minus"]);
   check(JSON.stringify(fp.map(x=>x[0]))===JSON.stringify(pl),[r,b,"plus"]);
   rec.push([r,b,fm,fp]);
 }
 const ods=[[5,7,6],[5,13,4],[17,5,4],[17,7,6],[17,13,6],[5,17,16],[17,313,312],[17,29,4],[29,17,16],[13,5,4],[11489,5,2]];
 for(const [a,q,d] of ods) check(ord(a,q)===d,[a,q,d]);
 const separators=[[157,313**2-1,5**4-1],[7,41761**2-1,17**4-1],[31,5**6-1,13**2-1],[5,601**2-1,5**6-1],
 [313,5**8-1,17**6-1],[7,18913**2-1,17**8-1],[13,184417**2-1,17**8-1]];
 for(const [q,a,b] of separators) check(a%q===0&&b%q!==0,[q,a,b]);
 const rad = n=>factor(n).reduce((a,b)=>a*b[0],1);
 let tested=0;
 for(let x=5;x<205;x+=4)for(let y=5;y<x;y+=4){
   const ax=factor(x*x-1).map(q=>q[0]).join(",");
   const ay=factor(y*y-1).map(q=>q[0]).join(",");
   if(ax!==ay)continue;
   for(const [p] of factor(x)) for(const [r] of factor(y)){
     let A=factor(x*x+1).map(z=>z[0]), B=factor(y*y+1).map(z=>z[0]);
     A=[...new Set([...A,p])].sort((a,b)=>a-b); B=[...new Set([...B,r])].sort((a,b)=>a-b);
     if(A.join(",")!==B.join(","))continue;
     const R=rad(x*(x**4-1)), T=rad(y*(y**4-1));
     check(R===T&& (p*r*((x*x-y*y)/4))%R===0,[x,y,p,r,R]);
     tested++;
   }
 }
 // Also use non-vacuous examples with equal signed supports but no prime-power hypothesis.
 // Core abstract conclusion skips prime powers and tests only the common primes outside p,r.
 let abstractTests=0;
 for(let x=5;x<205;x+=4)for(let y=5;y<x;y+=4) {
   for(let mask=0;mask<4;mask++){
     let a=mask%2===0?x*x-1:x*x+1;
     let b=mask%2===0?y*y-1:y*y+1;
     const F=factor(a).map(x=>x[0]).filter(p=>b%p===0);
     const D=F.reduce((p,q)=>p*q,1);
     check(((x*x-y*y)/4)%D===0,[x,y,D]);
     abstractTests++;
   }
 }
 return {rec,orders:ods.length,separators:separators.length,jointSyntheticCount:tested,abstractTests};
}

console.log(JSON.stringify(fixtures()));
