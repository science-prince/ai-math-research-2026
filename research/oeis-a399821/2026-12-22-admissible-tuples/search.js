
const d=+process.argv[2]||11, B=+process.argv[3]||80;
function primep(i){for(let p=2;p*p<=i;p++) if(i%p===0)return false;return i>=2}
const P=Array.from({length:3300},(_,i)=>i).filter(primep).slice(1);
function canon(a) { const s=a[0],z=a.at(-1); for(let i=1;i<a.length;i++){const u=a[i]-a[i-1],v=a[a.length-i]-a[a.length-i-1]; if(u<v)break; if(u>v)return a.slice().reverse().map(x=>z-x);} return a.map(x=>x-s) }
let mod=1, residues=[0], j=0, gmax=0;
while(gmax<=d){
 let q=P[j++], u=[];
 for(let z=0;z<q;z++)for(const x of residues)if((x+z*mod)%q)u.push(x+z*mod);
 residues=u;mod*=q;gmax=Math.max(...residues.slice(1).map((x,i)=>x-residues[i]),residues[0]+mod-residues.at(-1)); 
}
let cut=residues.findIndex((x,i)=>i&&x-residues[i-1]>d), init=[], s=[];
for(let t=0;t<residues.length;t++){const i=(cut+t)%residues.length, x=residues[i]+(cut+t>=residues.length?mod:0);
 if(s.length&&x-s.at(-1)>d){init.push(canon(s));s=[]}s.push(x);
} if(s.length)init.push(canon(s));
let beam=init.map(a=>[a,[]]), phases=0;
function longest(a,q,stop=0){
 if(q>a.length) return [[a,-1]];
 let cnt=new Int16Array(q), first=new Int32Array(q), lb=new Int32Array(q), rb=new Int32Array(q),
 last=new Int32Array(q), cutA=new Int16Array(q), best=new Int32Array(q), size=new Int32Array(q);
 for(let i=0;i<a.length;i++){
  const r=a[i]%q;
  if(q>d && i>0 && i+1<a.length && a[i+1]-a[i-1]>d){
   const n=i-last[r]-cnt[r]+cutA[r];if(n>size[r]){size[r]=n; lb[r]=last[r];rb[r]=i}
   last[r]=i+1;cutA[r]=cnt[r]+1;
  }
  cnt[r]++;
 }
 if(cnt.includes(0))return [[a,-1]];
 const out=[];
 for(let r=0;r<q;r++){
  if(a.length-cnt[r]<=stop)continue;
  if(q>d){
   const n=a.length-last[r]-cnt[r]+cutA[r];if(n>size[r]){size[r]=n;lb[r]=last[r];rb[r]=a.length}
   if(size[r]<=stop)continue;
   const b=[];for(let i=lb[r];i<rb[r];i++)if(a[i]%q!==r)b.push(a[i]);if(b.length>stop)out.push([b,r])
  } else {
   let b=[];for(const x of a)if(x%q!==r){if(b.length&&x-b.at(-1)>d){if(b.length>stop)out.push([b,r]);b=[]}b.push(x)}if(b.length>stop)out.push([b,r])
  }
 }
 return out;
}
function score(a,k){
 // Run density is helpful after low primes; bonus for already missing some small to medium classes.
 let w=a.length;
 if(B<=1||k>32)return w;
 for(let z=k+1; z<k+6 && z<P.length; z++){const p=P[z], c=new Int16Array(p);
  for(const x of a)c[x%p]++; let m=a.length;
  for(const v of c)m=Math.min(m,v);
  w-=m*.62;
 }
 return w;
}
for(;j<P.length&&P[j]<=beam[0][0].length;j++){
 const q=P[j], cand=[];
 const lim=j<10?0:(beam[0][0].length)*.65;
 for(const [a,p] of beam)for(const [b,r] of longest(a,q,lim))
  cand.push([b,r<0?p:p.concat([[q,r]]),score(b,j)]);
 if(!cand.length) throw Error('empty '+q+' '+lim);
 cand.sort((a,b)=>(b[2]-a[2])||(b[0].length-a[0].length));
 const seen=new Set();beam=[];
 for(const [a,p] of cand){const k=canon(a).join(',');if(seen.has(k))continue;seen.add(k);beam.push([a,p]);if(beam.length>=B)break}
 if(j%10===0)console.log(d,q,Math.max(...beam.map(([a])=>a.length)),beam.length)
}
let a=beam.sort((a,b)=>b[0].length-a[0].length)[0][0];
for(const p of P){if(p>a.length)break; if(new Set(a.map(x=>x%p)).size===p)throw Error('bad p '+p)}
for(let i=1;i<a.length;i++)if(a[i]-a[i-1]>d)throw Error('bad gap');
console.log(JSON.stringify({d,B,last:P[j-1],size:a.length,head:canon(a).slice(0,12),witness:canon(a).join(',')}));
