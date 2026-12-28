"use strict";

function pop(x){
 let k=0;
 for(x>>>=0;x;x=(x&(x-1))>>>0)k++;
 return k;
}
function setup(n){
 const N=2**n, Q=3**n, e=[];
 for(let i=0;i<n;i++) for(let j=i+1;j<n;j++){
  const sq=[];
  for(let b=0;b<N;b++) if((b&((1<<i)|(1<<j)))===0){
   sq.push([b,b|(1<<i),b|(1<<j),b|(1<<i)|(1<<j)]);
  }
  e.push([i,j,sq]);
 }
 const conf=Array.from({length:n+1},()=>[]);
 for(let t=0;t<N;t++) for(let s=0;s<N;s++) if((s&t)===0){
  let bad=0;
  e.forEach(([i,j],p)=>{
   if((t&((1<<i)|(1<<j)))===0)bad|=(1<<(2*p+1-(((s>>i)^(s>>j))&1)));
  });
  conf[pop(t)].push(bad);
 }
 const cubes=[];
 for(let q=0;q<Q;q++){
  let steps=q; const p=[],d=[];
  for(let i=0;i<n;i++){
   const j=steps%3; steps=Math.floor(steps/3);
   d.push(j);if(j!==2)p.push(q+(2-j)*3**i);
  }
  let m=0;
  for(let x=0;x<N;x++) if(d.every((j,i)=>j===2||j===((x>>i)&1)))m|=(1<<x);
  cubes.push([m>>>0,p]);
 }
 const rank=Array.from({length:N},(_,k)=>pop(k));
 const truthByRank=Array.from({length:2**(n+1)},(_,s)=>{
  let f=0;for(let x=0;x<N;x++)if((s>>rank[x])&1)f|=(1<<x);
  return f>>>0;
 });
 function graphs(f){
  let g=0;
  e.forEach(([i,j,sq],p)=>{
   for(const a of sq){
    let neg=0, side=0;
    for(let q=0;q<4;q++)if(((f>>>a[q])&1)===0){neg++;side=(q===1||q===2)?1:0;}
    if(neg===1) g|=(1<<(2*p+side));
   }
  });
  return g;
 }
 function frustration(g){
  const k=conf.findIndex(v=>v.some(bad=>(bad&g)===0));
  if(k<0)throw Error("no deletion certificate");
  return k;
 }
 function score(f){
  return cubes.reduce((a,[m,p])=>a+((((f&m)>>>0)===m && !p.some(q=>
      (((f&cubes[q][0])>>>0)===cubes[q][0])))?1:0),0);
 }
 function allBinate(f){
  for(let i=0;i<n;i++){
   let flags=0;
   for(let v=0;v<N;v++)if(!(v&(1<<i))){
    const a=(f>>>v)&1,b=(f>>>(v|(1<<i)))&1;
    if(a!==b) flags|=(1<<a);
    if(flags===3)break;
   }
   if(flags!==3)return false;
  }
  return true;
 }
 const symMax=Math.max(...truthByRank.map(score)),opt=truthByRank.filter(f=>score(f)===symMax);
 const math = (n===2?2:n===3?6:n===4?13:n===5?32:92);
 if(symMax!==math)throw Error("symmetric formula check");
 function signedOptimum(f) {
  for(const g of opt) for(let s=0;s<N;s++){
   let good=true;
   for(let x=0;x<N;x++)if(((f>>>x)&1)!==((g>>>(x^s))&1)){good=false;break;}
   if(good)return true;
  }
  return false;
 }
 function add(b,f,g,k,v){
  b[k].count++;
  if(v>b[k].max){b[k].max=v;b[k].winners=0;b[k].example=f.toString(16);b[k].graph=g.toString(16);}
  if(v===b[k].max)b[k].winners++;
 }
 function study(fs,label){
  const fresh=()=>Array.from({length:n+1},()=>({count:0,max:-1,winners:0,example:null,graph:null}));
  const all=fresh(),remaining=fresh();
  let seen=0,notSigned=0;
  for(const f of fs){
   const g=graphs(f),k=frustration(g),v=score(f);
   add(all,f,g,k,v);seen++;
   if(v===symMax&&!signedOptimum(f))notSigned++;
   if(!truthByRank.includes(f)&&allBinate(f)&&opt.every(x=>pop((f^x)>>>0)>1))add(remaining,f,g,k,v);
  }
  console.log("N",n,label,"CHECKED",seen,"SYMMETRIC",symMax,"TIED_NON_SIGNED_SYMMETRIC",notSigned);
  console.log("ALL",JSON.stringify(all));
  console.log("REG_H2",JSON.stringify(remaining));
 }
 return {N,study};
}
function* seq(n){for(let f=0;f<n;f++)yield f;}
function* rand(n,start){let x=start>>>0;for(let z=0;z<n;z++){x^=x<<13;x^=x>>>17;x^=x<<5;yield x>>>0;}}
for(const n of [2,3,4]){const z=setup(n);z.study(seq(2**z.N),"EXHAUSTIVE");}
const z=setup(5);z.study(rand(100000,0xe186dbf1),"SAMPLE_XORSHIFT32");
