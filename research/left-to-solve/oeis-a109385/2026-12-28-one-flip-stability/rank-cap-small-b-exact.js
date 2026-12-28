'use strict';
const crypto=require('node:crypto');
function bin(n,k){let v=1;for(let i=1;i<=k;i++)v=v*(n-i+1)/i;return Math.round(v);}
function tables(n){
  const nv=1<<n, nf=3**n;
  const pc=new Uint8Array(nv);for(let i=1;i<nv;i++)pc[i]=pc[i>>1]+(i&1);
  const p3=Array.from({length:n},(_,i)=>3**i);
  const faces=[];
  for(let k=0;k<nf;k++){
    let a=0,b=0,z=0,v=k,p=[];
    for(let i=0;i<n;i++,v=(v/3)|0){
      const d=v%3;
      if(d!==0)p.push(k-d*p3[i]);
      if(d===0||d===2)b|=1<<i;
      if(d===2)a|=1<<i;
    }
    for(let s=b;;s=(s-1)&b){
      if((s&a)===a)z=(z|(1<<s))>>>0;
      if(s===0)break;
    }
    faces.push([pc[b],z,p]);
  }
  return {pc,faces};
}
function primeCounts(n,faceRows,mask){
  const m=new Uint8Array(n+1);
  for(const [r,v,p] of faceRows){
    if(((v&mask)>>>0)!==v)continue;
    if(!p.some(i=>((faceRows[i][1]&mask)>>>0)===faceRows[i][1]))m[r]++;
  }
  return m;
}
const sha=crypto.createHash('sha256');
for(let b=1;b<=4;b++){
  const {faces}=tables(b), nv=1<<b, L=1<<nv;
  const thresh=Math.ceil(b/2)-1, w=bin(b,Math.floor(b/2));
  const bad=Array.from({length:3*b+5},()=>null);
  for(let f=0;f<L;f++){
    const m=primeCounts(b,faces,f);
    sha.update(String(b)+':'+String(f)+':'+[...m].join(',')+'\n');
    for(let n=b;n<=3*b+4;n++){
      if(bad[n])continue;
      const den=[];
      let wgt=1n;
      for(let r=Math.max(0,thresh);r<b;r++){const q=BigInt(bin(n-r,b-r));den[r]=q;wgt*=q;}
      let sum=0n;
      for(let r=Math.max(0,thresh);r<b;r++)sum+=BigInt(m[r])*wgt/den[r];
      if(sum>BigInt(w-m[b])*wgt)bad[n]={f,hist:[...m],sum:String(sum),scale:String(wgt),deficit:w-m[b]};
    }
  }
  console.log(JSON.stringify({b,lim:L,thresh,bad:bad.slice(b).map((v,i)=>[i+b,v]).filter(([_,v])=>v),firstTestedGood:bad.findIndex((a,i)=>a===null&&i>=b)}));
}
console.log('SHA256 transcript',sha.digest('hex'));
