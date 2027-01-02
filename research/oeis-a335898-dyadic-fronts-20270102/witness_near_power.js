#!/usr/bin/env node
'use strict';
// Exact paper-backed finite witnesses, and constructive two-grid control.
const fs=require('node:fs');
const K=85,R=[0n,6n,28n],Wr=[0n,0n,7n],D=[0n,0n,13n,111n],Sl=[0n,0n,0n,10n];
const V=k=>1n<<BigInt(k),ceil3=x=>(x+2n)/3n;
const max=(...x)=>x.reduce((a,b)=>a>b?a:b),min=(...x)=>x.reduce((a,b)=>a<b?a:b);
for(let k=3;k<=K;k++){
 let v=V(k);R[k]=v*(R[k-1]+1n);Wr[k]=R[k-1]+1n;
 if(k>=4){let w=D[k-1]+1n;D[k]=v*w+BigInt(k%2);Sl[k]=w-2n*v-4n;}
}
const RM=Array.from({length:K+1},()=>new Map()),LM=Array.from({length:K+1},()=>new Map());
function rank(k,s,left){
 const len=left?Sl[k]:Wr[k],M=left?LM:RM;
 if(s<0n||s>len)throw Error('out of rank domain '+[k,s,left,len]);
 if(!s)return 0n;
 if(k===(left?3:2))return s-s/3n;
 if(M[k].has(s))return M[k].get(s);
 const v=V(k),q=s/v,r=s%v,c=rank(k-1,q,left),o=c%2n;
 const b=r?rank(k-1,q+1n,left)-c:0n,z=v*o+r*b;
 let ans;
 if(!left){
   let last=r>0n?b===1n&&(z-1n)%3n===0n:
     c>rank(k-1,q-1n,false)&&((o===1n?v:2n*v)-1n)%3n===0n;
   ans=2n*((c/2n)*ceil3(2n*v)+ceil3(z))-BigInt(last);
 }else{
   const t=k%2?s-1n:s, u=t/v, d=rank(k-1,u,true), f=rank(k-1,u+1n,true)-d;
   const last=f===1n&&((d%2n?v:2n*v)-1n-t%v)%3n===0n;
   const h=(c/2n)*ceil3(2n*v)+ceil3(2n*v)-ceil3(2n*v-z);
   ans=2n*h+(k%2?-BigInt(last):BigInt(last));
 }
 M[k].set(s,ans);return ans;
}
const bit=(k,s,l)=>rank(k,s,l)-rank(k,s-1n,l)===1n;
function cfg(k,l){
 let v=V(k),W=(l?D[k-1]:R[k-1])+1n, v2=v+(l?-1n:1n);
 let gate=l?v*Sl[k-1]-W-3n:W-2n;
 return {v,v2,W,gate};
}
function boundedSearch(k,l){
 const {v,v2,W,gate}=cfg(k,l),level=k-1;
 const queue=[[0n,gate]], cap=100000;
 let seen=0;
 while(queue.length&&seen++<cap){
   const [lo,hi]=queue.pop();if(hi-lo<1n)continue;
   const a=1n+(W+lo)/v,b=1n+(W+hi-1n)/v;
   const c=1n+lo/v2,d=1n+(hi-1n)/v2;
   if(rank(level,b,l)===rank(level,a-1n,l)||rank(level,d,l)===rank(level,c-1n,l))continue;
   if(bit(level,a,l)&&bit(level,c,l)){
      const aa=(a-1n)*v-W,bb=(c-1n)*v2;
      const st=max(0n,aa,bb),en=min(gate,aa+v,bb+v2);
      if(en-st>=2n)return st;
   }
   if(hi-lo===1n)continue;
   const m=(lo+hi)/2n;queue.push([m,hi],[lo,m]);
 }
 throw Error('finite case not witnessed '+k+' '+l+' '+seen);
}
function getcell(level,l,B,C,W,lo,hi){
 const leftSmall=B<=C,s=leftSmall?B:C,b=leftSmall?C:B;
 const o=leftSmall?-W:0n,p=leftSmall?0n:-W;
 const j0=(lo-o+s-1n)/s;
 if(o+(j0+3n)*s>hi)throw Error('insufficient full cells '+level);
 for(let j=j0;j<j0+3n;j++){
   const r=o+j*s;
   if(!bit(level,j+1n,l))continue;
   const u=(r-p)/b;
   for(let q=u;q<=u+1n;q++){
     const u0=p+q*b, a=max(r,u0,lo),z=min(r+s,u0+b,hi);
     if(5n*(z-a)>=2n*s&&bit(level,q+1n,l))return [a,z];
   }
 }
 throw Error('periodic grid intersection failed '+level+' '+l);
}
function constructive(k,l){
 const {v,v2,W,gate}=cfg(k,l);let e=k-1,B=v,C=v2;
 while(e>4&&10n*B*V(e)<=W){B*=V(e);C*=V(e);e--;}
 if(e<5||W<10n*B||W>=10n*B*V(e))throw Error('coarse choice '+k);
 const w=V(e), raw=min(gate,98n*W/100n+1n);
 let so=null;
 for(let h=0n;h<=4n;h++){
   const a=max(C,(3n*h*w+1n)*B-W,0n);
   const z=min(raw,(2n*w-1n)*C,((3n*h+2n)*w-1n)*B-W,2n*w*B);
   if(z-a>=4n*B){so=getcell(e,l,B,C,W,a,z);break;}
 }
 if(!so)throw Error('bottom overlaps '+k+' '+l);
 while(e<k-1){
   e++;B/=V(e);C/=V(e);
   const m=max(B,C);
   so=getcell(e,l,B,C,W,so[0]+m,so[1]-m);
 }
 if(so[1]-so[0]<2n)throw Error('one grid point only');
 return so[0];
}
function detail(k,l,t){
 const {v,v2,W,gate}=cfg(k,l);
 const two=[];for(let d=0n;d<2n;d++){
   const a=1n+(W+t+d)/v,b=1n+(t+d)/v2;
   if(!bit(k-1,a,l)||!bit(k-1,b,l)||t+d>=gate)throw Error('witness validation');
   two.push([a.toString(),b.toString()]);
 }
 return {k,left:l,offset:t.toString(),two};
}
const small=[];
for(let k=3;k<=9;k++)small.push(detail(k,false,boundedSearch(k,false)));
for(let k=7;k<=9;k++)small.push(detail(k,true,boundedSearch(k,true)));
for(let k=10;k<=K;k++)for(const l of [false,true]){
  const r=detail(k,l,constructive(k,l));
  if([10,11,16,28,50,85].includes(k))
    console.log('proof grid control k='+k+' side='+(l?'left':'right')+' offset_digits='+r.offset.length);
}
console.log('finite_gate_rows='+small.length+' constructive_grid_checks='+2*(K-9));
for(const r of small)console.log(JSON.stringify(r));
if(process.argv[2])fs.writeFileSync(process.argv[2],JSON.stringify(small,null,2)+'\n');
console.log('NEAR_POWER_GATE_REPLAY_EXIT0');
