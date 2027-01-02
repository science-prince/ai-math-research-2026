#!/usr/bin/env node
'use strict';
const {createHash}=require('node:crypto');
const N=4800,p=[0,1],S=new Set(p),g=[1],f=new Map(),two=new Map(),prev=new Map();
const add=(m,k)=>m.set(k,(m.get(k)||0)+1);
for(let i=1;i<N;i++){
  let d=g[i-1],e=0;
  for(let j=0;j<=i;j++)if(S.has(p[j]+d))e++;
  let z=1+e;
  add(f,d);
  if(z<1+f.get(d)+(two.get(d)||0)||z<=(prev.get(d)||0))throw Error('debt '+i);
  prev.set(d,z);add(two,d+z);
  p.push(p[i]+z);S.add(p[i+1]);g.push(z);
}
console.log('n='+g.length+' sha256='+createHash('sha256').update(g.join(',')).digest('hex'));
let works=0;
for(let N of [1792,2000,2207,2500,3210,4000,4500]){
  let t=Math.floor(Math.sqrt(225*N/112));
  while(112*(t+1)**2<=225*N)t++;
  while(112*t*t>225*N)t--;
  if(t<60)throw Error('threshold');
  const C=Math.floor(2*t/3),s=Math.floor(t/15);
  for(let r=0;r<g.length-N;r+=137){
    let sum=0,U=new Set(),weighted=0,inside=0;
    for(let i=r;i<=r+N;i++){
      sum+=g[i];
      if(i<r+N){
        const u=g[i],v=g[i+1],k=u+','+v;
        if(U.has(k))throw Error('repeat');U.add(k);
        weighted+=u+v;inside+=Number(u+v<=C);
      }
    }
    let holes=C*(C-1)/2-inside;
    if(2*holes<(s-2)*(s-3))throw Error('holes');
    let bsum=t*(t*t-1)/3+(N-t*(t-1)/2)*(t+1);
    if(2*(weighted-bsum)<(t+1-C)*(s-2)*(s-3))throw Error('weights');
    if(7n*(64n*BigInt(sum)+5n*BigInt(N))**2n<6400n*BigInt(N)**3n)throw Error('constant');
    works++;
  }
}
for(let t=60;t<=20060;t++){
  const s=Math.floor(t/15),m=Math.floor(2*t/15),y=s-3,l=s-2;
  const i1=Math.ceil(t/15),i2=Math.floor(3*t/10),q=i2+1;
  if(!(i1-y>=1&&m-y>=l&&i2+q+y<=Math.floor(2*t/3)&&
    2*(i2-i1+1-m-l+1)*(y+1)>=l*y))throw Error('floors '+t);
}
console.log('actual_local_blocks='+works+' exact_floor_parameter_checks=20001');
console.log('INDEPENDENT_HASHSET_ECHO_AND_WEIGHT_EXIT0');
