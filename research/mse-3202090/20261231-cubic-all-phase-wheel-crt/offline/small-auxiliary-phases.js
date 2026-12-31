function explore(limit){
const P=Array.from({length:limit-4},(_,i)=>i+5).filter(r=>!Array.from({length:Math.max(0,Math.floor(Math.sqrt(r))-1)},(_,i)=>i+2).some(d=>r%d===0));
const gcd=(a,b)=>b?gcd(b,a%b):a;const R=[];
for(const r of P){
 const image=new Uint8Array(r);for(let a=0;a<r;a++)image[(((a*a%r)*a%r)-a+r)%r]=1;
 const bad=[];
 for(let a=1;a<r;a++){
   let h=1,z=a;while(z!==1){z=z*a%r;h++;}if(h%2===1)continue;
   const L=6*h/gcd(6,h);let ok=true, power=1;const marks=new Set();
   for(let e=0;e<L;e++){if(e%6===2||e%6===4){const t=(power-a+r)%r;if(image[t]){ok=false;break;}marks.add(t);}power=power*a%r;}
   if(ok)bad.push([a,h,[...marks]]);
 }
 if(bad.length)R.push({r,bad});
}
return {primeModuli:P.length,residuePairs:P.reduce((t,r)=>t+r-1,0),marked:R};
}
console.log(JSON.stringify(explore(199),null,2));
