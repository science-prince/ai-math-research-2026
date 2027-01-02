#!/usr/bin/env node
'use strict';
const {createHash}=require('node:crypto');
const D=[0,0,13,111];
for(let k=4;k<=6;k++)D[k]=(2**k)*(D[k-1]+1)+Number(k%2===1);
const N=D[6]+3,a=new Uint8Array(N+1);a[1]=a[2]=1;
let x=1,y=1;
for(let n=3;n<=N;n++){
  const z=x+y;if(z>255)throw Error('width');
  a[n]=z;x=y;y=a[Math.floor(n/z)];
}
console.log('N='+N+' sha256='+createHash('sha256').update(a).digest('hex'));
let old=[],passed=0;
for(let k=3;k<=6;k++){
  let v=2**k,P=D[k-1],E=v*(P+1),S=P-3,G=0,force=0,tags=0;
  let cur=[0];
  for(let s=1;s<=S;s++){
    let i=E-s,g=v/2-a[Math.floor(i/v)],actual=v/2-a[Math.floor(i/a[i])];
    let low=v-a[D[k]-s+1];
    if(![g,actual,low].every(u=>u===0||u===1))throw Error('binary');
    G+=low;force+=g;tags+=actual;cur.push(G);
    if(k>=4&&Math.abs(G-2*tags)>1)throw Error('shift');
    if(k>=4&&Math.abs(3*G-2*force)*v>6*force+9*v)throw Error('error bound');
    if(k>=4){
      let q=Math.floor(s/v),r=s%v;
      let exactForce=v*old[q]+(r>0?r*(old[q+1]-old[q]):0);
      if(force!==exactForce)throw Error('quotient prefix');
      if(s<=v&&low!==Number((s-1)%3!==2))throw Error('terminal collar');
    }
  }
  old=cur;
  console.log('k='+k+' v='+v+' S='+S+' low='+G+' D='+D[k]);passed+=S;
}
console.log('exact_backward_prefixes='+passed);
console.log('INDEPENDENT_LEFT_FORCING_COUNTS_EXIT0');
