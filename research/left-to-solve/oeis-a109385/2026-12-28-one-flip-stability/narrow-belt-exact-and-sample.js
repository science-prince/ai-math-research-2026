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

for(let d=0;d<=8;d++){
 const maxCases=d<=4?2**(1<<d):35000,nv=1<<d,nf=3**d;
 const p3=Array.from({length:d},(_,i)=>3**i);
 const pc=new Uint8Array(nv),first=new Uint16Array(nf),second=new Uint16Array(nf),vid=new Uint16Array(nf);
 const den=[],ers=[];
 for(let i=1;i<nv;i++)pc[i]=pc[i>>1]+(i&1);
 for(let f=0;f<nf;f++){
  let x=f,s=0,j=0,P=[];
  for(let h=0;h<d;h++,x=(x/3)|0){
   const r=x%3;if(r===1)j++;if(r===2)s|=1<<h;
   if(r!==0)P.push(f-r*p3[h]);
   if(r===0&&first[f]===0){first[f]=f+p3[h];second[f]=f+2*p3[h];}
  }
  ers.push(P);vid[f]=s;den.push(bin(d+pc[s],pc[s])*bin(d+j,j));
 }
 const gcd=(a,b)=>b?gcd(b,a%b):a, q=[...new Set(den)];
 const lcm=q.reduce((a,b)=>a/gcd(a,b)*b,1);
 const weight=Float64Array.from(den.map(i=>lcm/i));
 const F=new Uint8Array(nv),on=new Uint8Array(nf);
 let random=0xc6514f2d+d*263;
 const rand=()=>{random^=random<<13;random^=random>>>17;random^=random<<5;return random>>>0;};
 let best=0, over=0, bestHoles=null, firstOver=null;
 if(d>=5){
  F.fill(1);
  const p=(1<<(d>>1))-1;
  F[p]=0;F[(nv-1)^p]=0;
 }
 function score(){
  for(let f=nf-1;f>=0;f--) on[f]=first[f]!==0?on[first[f]]&on[second[f]]:F[vid[f]];
  let s=0;
  for(let f=0;f<nf;f++)if(on[f]&&!ers[f].some(j=>on[j]))s+=weight[f];
  return s;
 }
 for(let i=0;i<maxCases;i++){
  if(d<=4){for(let h=0;h<nv;h++)F[h]=(i>>>h)&1;}
  else if(i>0){
   const mode=i%4;if(mode===0){
    const theta=rand()%100;for(let h=0;h<nv;h++)F[h]=(rand()%100)<theta?1:0;
   }else{
    F.fill(1);const c=1+rand()%(mode===1?6:mode===2?12:25),done=new Set();
    while(done.size<c)done.add(rand()%nv);
    for(const h of done)F[h]=0;
   }
  }
  const s=score();if(s>best){best=s;if(d>4)bestHoles=Array.from(F.entries()).filter(v=>!v[1]).map(v=>v[0]);}
  if(s>lcm){over++;if(firstOver===null)firstOver=Array.from(F.entries()).filter(v=>!v[1]).map(v=>v[0]);}
 }
 console.log(JSON.stringify({d,maxCases,lcm,best,ratio:best/lcm,over,firstOver,bestHoles}));
}
