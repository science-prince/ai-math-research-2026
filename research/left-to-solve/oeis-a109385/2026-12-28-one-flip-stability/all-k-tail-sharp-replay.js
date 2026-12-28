"use strict";
function C(n,k){if(k<0||k>n)return 0n;k=Math.min(k,n-k);let x=1n;for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);return x;}
function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}
function reduce(n,d){const g=gcd(n,d);return [n/g,d/g];}
for(let k=2;k<64;k++){
 const r=Math.ceil(k/2),a=r-1,H=k-a,N=2*k+1;
 let p=0n,q=1n,prior;
 for(let h=1;h<=H;h++){
  const j=k-h;
  const u=C(k,h)*C(j,Math.floor(j/2)),v=C(N+h,h)*C(j,a);
  if(h>1){
   const oldj=j+1;
   if(u*prior[1]*BigInt((3*k-oldj+2)*(oldj-a))!==v*prior[0]*BigInt(Math.ceil(oldj/2)*oldj))
    throw Error("ratio derivation check failed");
  }
  prior=[u,v];
  [p,q]=reduce(p*v+q*u,q*v);
 }
 if(p>=q)throw Error("coefficient bound failed");
 if(k<=6||k>=60)console.log("FINITE_K",k,"NUM",p.toString(),"DEN",q.toString());
}
for(let k=64;k<=67;k++){
 const m=Math.floor(k/4)+1,j=Math.floor(k/2);
 const z=BigInt(k*(k+1)),u=2n**BigInt(m),v=4n**BigInt(j);
 const [p,q]=reduce(z*(v+2n*3n**BigInt(j)*u),u*v);
 if(p>=q)throw Error("exact tail-envelope base failed");
 console.log("INFINITE_BASE",k,"NUM",p.toString(),"DEN",q.toString());
}
function productChains(A,B,shift){
 let left=A.slice(),right=B.slice(),ans=[];
 while(left.length&&right.length){
  const l=left[0],r=right[right.length-1];
  const row=right.map(y=>l|(y<<shift));
  for(let i=1;i<left.length;i++)row.push(left[i]|(r<<shift));
  ans.push(row);left=left.slice(1);right=right.slice(0,-1);
 }
 return ans;
}
function SCD(d){
 let all=[[0]];
 for(let j=0;j<d;j++)all=all.flatMap(A=>productChains(A,[0,1],j));
 return all;
}
function pop(x){let s=0;while(x){x&=x-1;s++;}return s;}
let checks=0,cubes=0,chainTotal=0;
for(let k=2;k<=13;k++){
 for(let h=2;h<=k;h++){
  const j=k-h,r=Math.ceil(k/2);
  if(j<r-1)continue;
  const left=SCD(h),right=SCD(j);
  const s=left.find(A=>A[0]===0).find(v=>pop(v)===1);
  const chosen=Array.from({length:h},(_,i)=>1<<i).find(z=>z!==s);
  let removed=0, count=0,seen=new Uint8Array(1<<k);
  for(const A0 of left){
   let A=A0;
   if(A.includes(chosen)){
    if(A[0]!==chosen)throw Error("singleton not start");removed++;A=A.slice(1);
   }
   for(const B of right)for(const p of productChains(A,B,h)){
    const rHits=p.filter(x=>pop(x)===r).length;
    if(rHits!==1)throw Error("missing central rank");
    for(let h0=0;h0<p.length;h0++){
     const u=p[h0];
     if((u&((1<<h)-1))===chosen||seen[u]++)throw Error("not disjoint");
     if(h0&&((p[h0-1]&u)!==p[h0-1]||pop(u)!==pop(p[h0-1])+1))throw Error("nonchain");
     cubes++;
    }
    count++;
   }
  }
  if(removed!==1|| BigInt(count)!==C(k,r)-C(j,r-1))throw Error("width wrong");
  for(let x=0;x<seen.length;x++)if(seen[x]!==+((x&((1<<h)-1))!==chosen))throw Error("coverage missed");
  checks++;chainTotal+=count;
 }
}
console.log("EXACT_FINITE_K",62,"TAIL_BASES",4,"SCD_DIMENSION_SPLITS",checks,"SCD_VERTICES_READ",cubes,"SCD_CHAINS_READ",chainTotal);
