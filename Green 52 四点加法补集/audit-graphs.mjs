function enumerate(d){
 const N=1<<d, basic=[0,...Array.from({length:d},(_,i)=>1<<i)];
 const free=[...Array(N).keys()].filter(x=>!basic.includes(x)), nf=4**free.length;
 const f=new Uint8Array(N), R=new Uint8Array(N);
 const maps=[];
 for(let c=0;c<4**d;c++){
   const L=new Uint8Array(N);
   for(let h=1;h<N;h++){const q=h&-h,i=31-Math.clz32(q);L[h]=L[h^q]^((c>>(2*i))&3);}
   maps.push(L);
 }
 const pairs=Array.from({length:N},(_,h)=>[...Array(N).keys()].filter(a=>a<(a^h)));
 let nostart=0, impossible=0, first=null;
 const t0=Date.now();
 for(let c=0;c<nf;c++){
   let k=c;
   for(const u of free){f[u]=k&3;k>>>=2;}
   let a0=true;
   for(let h=1;h<N;h++){
     let mask=0;
     for(const a of pairs[h]){mask|=1<<(f[a]^f[a^h]);if(mask===15)break;}
     R[h]=mask;
     if(!(mask&1))a0=false;
   }
   if(a0)continue;
   nostart++;
   let did=false;
   for(let l=1;l<maps.length;l++){
     const L=maps[l];let h=1;
     while(h<N&&(R[h]>>L[h]&1))h++;
     if(h===N){did=true;break;}
   }
   if(!did){impossible++; if(!first)first={c,f:[...f],R:[...R]};}
 }
 return {d,N,nf,nostart,impossible,first,seconds:(Date.now()-t0)/1000};
}
const explicit=Array.from({length:5},(_,m)=>enumerate(m));
if(explicit.some(x=>x.impossible!==0)) throw new Error('explicit selector search failed');
console.log('EXPLICIT',JSON.stringify(explicit));
// Independent finite check: represent the two Boolean coordinates as truth-table masks.
// A fixed first output linear functional leaves consistency of the second as a bitset
// intersection, rather than enumerating full candidate linear maps against each vector f.
const even=x=>{let s=0;while(x){s^=1;x&=x-1;}return s===0;};
function checkDirectionMasks(m){
 const N=1<<m,support=[...Array(N).keys()].filter(x=>x && (x&(x-1)));
 const cnt=1<<support.length;const masks=new Uint32Array(cnt);
 const derivatives=new Uint32Array(cnt*N);
 for(let w=0;w<cnt;w++){
   let U=0;for(let i=0;i<support.length;i++)if(w>>i&1)U|=1<<support[i];
   masks[w]=U;
   for(let h=1;h<N;h++){
     let V=0;for(let x=0;x<N;x++)if((U>>x^U>>(x^h))&1)V|=1<<x;
     derivatives[w*N+h]=V;
   }
 }
 const evenMasks=new Uint32Array(N);
 for(let h=1;h<N;h++){let B=0;for(let beta=0;beta<N;beta++)if(even(beta&h)) B|=1<<beta;evenMasks[h]=B;}
 const E=(1<<N)-1;
 const r=new Uint8Array(N); let none=0, zeroOK=0, otherOK=0, checks=0;
 for(let g=0;g<cnt;g++)for(let k=0;k<cnt;k++){
   let zero=true;
   for(let h=1;h<N;h++){
      const a=derivatives[g*N+h], b=derivatives[k*N+h];
      const hasZero=!!(E&~(a|b));
      r[h]=Number(hasZero)|((a&~b)?2:0)|((~a&b)?4:0)|((a&b)?8:0);
      if(!hasZero) zero=false;
   }
   if(zero){zeroOK++;continue;}
   let found=false;
   for(let alpha=0;alpha<N&&!found;alpha++){
      let opts=E;
      for(let h=1;h<N&&opts;h++){
          const allowed=r[h]>>(even(alpha&h)?0:1)&5;
          if(allowed===0)opts=0;
          if(allowed===1)opts&=evenMasks[h];
          if(allowed===4)opts&=~evenMasks[h];
      }
      checks++;
      if(opts)found=true;
   }
   if(found)otherOK++;
   else none++;
 }
 if(none)throw new Error('uncovered candidate');
 return {m,restrictedScalarFunctions:cnt,normalizedPairs:cnt*cnt,zeroOK,otherOK,none,scalarChoicesChecked:checks};
}
function q3Local(){
 const pop=x=>{let z=0;while(x){x&=x-1;z++;}return z;};
 const labels=[0,1,2,3,4,5,6,7];
 const s=[0,1,2,4], validNoPair=[], validWithPair=[];
 for(let a=0;a<256;a++){
   const u=labels.filter(x=>a>>x&1);
   const covers=labels.every(x=>s.some(k=>u.includes(x^k)));
   const pair=u.some(x=>u.includes(x^7));
   if(pair&&!covers)throw new Error('antipodal pair failed to cover');
   if(covers)(pair?validWithPair:validNoPair).push(a);
 }
 const flat=[];
 for(const ell of labels.filter(ell=>pop(ell)%2))for(const bit of [0,1])
   flat.push(labels.filter(x=>pop(x&ell)%2===bit).reduce((m,x)=>m|(1<<x),0));
 flat.sort((a,b)=>a-b);
 if(JSON.stringify(flat)!==JSON.stringify(validNoPair))throw new Error('fiber types differ');
 return {subsets:256,withAntipodalPair:validWithPair.length,withoutAntipodalPair:validNoPair.length,planes:flat};
}
const t=Date.now();
const data=Array.from({length:5},(_,m)=>checkDirectionMasks(m));
const q3=q3Local();
const result={data,q3,seconds:(Date.now()-t)/1000};
if(typeof console!=='undefined')console.log(JSON.stringify(result));

for(let m=0;m<explicit.length;m++){
 if(explicit[m].nf!==data[m].normalizedPairs||explicit[m].nostart!==data[m].otherOK||explicit[m].impossible!==data[m].none)
   throw new Error('audits disagree');
}
console.log('PASS: independent full enumeration results agree');
