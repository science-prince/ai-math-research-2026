"use strict";
const assert=require("node:assert/strict");
const m=Number(process.argv[2]||8),mode=process.argv[3]||"random",lim=Number(process.argv[4]||30),S=m+4;
assert(m>=4&&m%4===0&&m<=20);
const band=(1<<m)-1, cap=1<<S;
const key=w=>w.join();
function step(w){
 let b=band;
 for(let i=0;i<w.length;i++){
   let a=w[i];
   if(!(a&1)){const z=a|b,c=(z+1)&~z;a|=c;b|=c;}
   w[i]=a>>>1;
 }
 return b;
}
const gcd=(a,b)=>b?gcd(b,a%b):a;
let rng=0x83818381;
function prng(){
  rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return rng>>>0;
}
function parity(n){let p=0;while(n){p^=1;n&=n-1;}return p;}
function classify(period){
 const r=period.length;
 if(period.some(b=>b>=cap))return {r,bad:true};
 const L=r*S/gcd(r,S);
 const lab=Array.from({length:S},(_,j)=>j);
 const pairs=[];
 for(let x=0;x<L;x++){
   const a=((cap-1)^period[x%r])>>>m;
   if(!a)continue;
   assert((a&(a-1))===0);
   const d=m+31-Math.clz32(a),i=x%S,j=(x+d)%S;
   const u=lab[i],v=lab[j];lab[i]=v;lab[j]=u;
   pairs.push([u,v]);
 }
 // lab is a monodromy permutation. Its repeated action generates
 // all contact pairs beyond the first common time/slot period.
 const got=new Set();
 for(const [a,b] of pairs){
   if(got.has(Math.min(a,b)*S+Math.max(a,b)))continue;
   let i=a,j=b;
   do {got.add(Math.min(i,j)*S+Math.max(i,j));i=lab[i];j=lab[j];}while(!(i===a&&j===b)&&!(i===b&&j===a));
 }
 return {r,bad:false,got:got.size,missing:S*(S-1)/2-got.size};
}

assert(m===8);
const initial=[69,186,234,279,1016,37,1754,261];
const first6=initial.slice(0,6);
let states=new Map(), st=first6.slice(), bs=[];
while(!states.has(key(st))){
 states.set(key(st),bs.length);
 bs.push(step(st));
 // step expected seven coordinates; allow variable row count below.
}
const t0=states.get(key(st));assert(t0===0);assert(bs.length%2===0);
const P=bs.length;
function turn(w,b){const c=w&1?0:(w|b)+1 & ~(w|b);return [(w|c)>>>1,b|c];}
const next={};
for(let w=0;w<cap;w++)if(parity(w)){
 let cur=w;
 for(const b of bs)cur=turn(cur,b)[0];
 assert(parity(cur)&&cur<cap);next[w]=cur;
}
const assigned={}, groups={};
for(const s in next){
 let u=Number(s);
 const where=new Map(), path=[];
 while(!(u in assigned)&&!where.has(u)){where.set(u,path.length);path.push(u);u=next[u];}
 if(!(u in assigned)){
  const orbit=path.slice(where.get(u));
  const ref=Math.min(...orbit);
  groups[ref]=[orbit,0,Number(s)];
  assigned[u]=ref;
 }
 const id=assigned[u];
 for(const w of path)assigned[w]=id;
 groups[id][1]++;
}
let out=[];
for(const ref of Object.keys(groups).map(Number).sort((a,b)=>a-b)){
 const [orbits,pop,ancestor]=groups[ref];
 let cur=ref;
 const T=[];
 for(let b0=0;b0<orbits.length;b0++){
  for(const b of bs){const [n,seen]=turn(cur,b);T.push(seen);cur=n;}
 }
 assert(cur===ref);
 out.push({ref,orbits,pop,ancestor,...classify(T),genuine:assigned[initial[6]]===ref});
}
console.log(JSON.stringify({earlier6P:P,total:Object.keys(next).length,len:out.length},null,0));
const census={};for(const row of out){
 const key=row.bad?"overlong":String(row.missing);
 const c=census[key]??{orbits:0,states:0};
 c.orbits++;c.states+=row.pop;census[key]=c;
}
const digest=require("node:crypto").createHash("sha256").update(JSON.stringify(out)).digest("hex");
console.log(JSON.stringify({census,digest,genuine:out.find(r=>r.genuine),exceptions:out.filter(r=>r.bad||r.missing).slice(0,12)}));
const alternatives=Object.keys(next).map(Number).filter(s=>out.find(r=>r.ref===assigned[s]).missing).map(s=>[s,parity(s),(s^initial[6]).toString(2).split('1').length-1,(s).toString(2).split('1').length-1,assigned[s]]).sort((a,b)=>a[2]-b[2]);
console.log(JSON.stringify({alternatives,originalPop:initial[6].toString(2).split('1').length-1}));
assert(Object.values(census).reduce((a,x)=>a+x.states,0)===Object.keys(next).length);
