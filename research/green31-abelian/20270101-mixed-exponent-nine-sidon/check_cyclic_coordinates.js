'use strict';
// Independent tower-field model. Check pair sums in explicit cyclic coordinates.
function ck(v,msg){if(!v)throw new Error(msg||'check failed')}
const F3={n:3,add:(a,b)=>(a+b)%3,neg:a=>(3-a)%3,mul:(a,b)=>(a*b)%3,len:1};
function qm(F,x,n){
 let out=1;while(n>0){if(n%2)out=F.mul(out,x);x=F.mul(x,x);n=Math.floor(n/2);}
 return out;
}
function ext(B,d,chosen=null){
 if(d===1) return {...B,digits:x=>[x],enc:a=>a[0]};
 const q=B.n,N=q**d;
 const dec=(x,k=d)=>Array.from({length:k},(_,i)=>Math.floor(x/q**i)%q);
 const enc=a=>a.reduce((n,v,i)=>n+v*q**i,0);
 function divides(a,x){
  const b=a.slice(),k=x.length-1;
  for(let j=b.length-1-k;j>=0;j--){
   const v=b[j+k];if(v) for(let i=0;i<=k;i++)b[i+j]=B.add(b[i+j],B.neg(B.mul(v,x[i])));
  }
  return b.every(x=>!x);
 }
 let mod=chosen;
 if(!mod) for(let t=1;t<N;t++){
   const a=dec(t).concat([1]); if(!a[0]||!a[1])continue;
   let ok=true;
   for(let k=1;k<=Math.floor(d/2)&&ok;k++)for(let x=0;x<q**k&&ok;x++)if(divides(a,dec(x,k).concat([1])))ok=false;
   if(ok){mod=a;break;}
 }
 ck(mod,'irreducible polynomial not found');
 const digs=Array.from({length:N},(_,x)=>dec(x));
 const add=(a,b)=>enc(digs[a].map((x,i)=>B.add(x,digs[b][i])));
 const neg=a=>enc(digs[a].map(x=>B.neg(x)));
 const cache=new Map();
 function mul(x,y){
  if(!x||!y)return 0;if(x===1)return y;if(y===1)return x;
  if(x>y)[x,y]=[y,x];
  const k=x*N+y, f=cache.get(k);if(f!==undefined)return f;
  const tmp=Array(2*d-1).fill(0);
  for(let i=0;i<d;i++)for(let j=0;j<d;j++)if(digs[x][i]&&digs[y][j])
    tmp[i+j]=B.add(tmp[i+j],B.mul(digs[x][i],digs[y][j]));
  for(let j=tmp.length-1;j>=d;j--)if(tmp[j])for(let i=0;i<d;i++)
    tmp[j-d+i]=B.add(tmp[j-d+i],B.neg(B.mul(tmp[j],mod[i])));
  const out=enc(tmp.slice(0,d));cache.set(k,out);return out;
 }
 return {n:N,add,neg,mul,digits:x=>digs[x],enc,len:B.len*d,mod};
}
function digits3(x,m){return Array.from({length:m},(_,i)=>Math.floor(x/3**i)%3);}
function run(r,s){
 const K=ext(F3,r),q=K.n;
 let F,C,zero,pick,udim;
 if(s%3===0){
  C=ext(K,s/3);
  function trace(a){
   let t=0,k=a;for(let i=0;i<C.len;i++){t=C.add(t,k);k=qm(C,k,3);}return t;
  }
  const Q=C.n;
  const squares=new Set(Array.from({length:Q},(_,x)=>C.mul(x,x)));
  const b=Array.from({length:Q-1},(_,i)=>i+1).find(x=>trace(x)&&!squares.has(C.add(C.mul(x,x),1)));
  ck(b,'Artin–Schreier parameter');
  F=ext(C,3,[C.neg(b),C.neg(1),0,1]);
  pick=x=>x%q; // all fields encoded by nested positional blocks
  zero=x=>x%Q===0;
  udim=2*s/3;
 }else{
  F=ext(K,s);
  pick=x=>x%q;
  udim=Math.floor(s/2);
  zero=x=>x%q===0&&x<q**(udim+1);
 }
 const N=F.n,m=F.len;
 ck(N===q**s);
 const {add,neg,mul}=F;
 function group(g,h){
  const [a,z]=g,[b,w]=h,u=add(a,b);
  return [u,add(add(z,w),pick(mul(mul(a,b),u)))];
 }
 const S=[];
 for(let x=0;x<N;x++){const k=pick(x);if(k<K.neg(k)||zero(x)){
  const a=mul(x,x);S.push([x,add(a,neg(pick(a)))]);
 }}
 ck(S.length===(q-1)*q**(s-1)/2+q**udim,'card');
 // Fix elementary order-three generators in the first coordinate:
 const basis=Array.from({length:m},(_,j)=>3**j);
 const X=basis.slice(r).map(y=>add(y,neg(qm(K,pick(qm(F,y,3)),q/3))));
 const gs=basis.map((a,j)=>[j<r?a:X[j-r],0]);
 function scaled(g,k){
  let a=[0,0];for(let i=0;i<k;i++)a=group(a,g);return a;
 }
 function encode([x,z]){
  const digits=digits3(x,m), coeff=[], other=digits.slice(r);
  let so=[0,0];
  for(let j=r;j<m;j++)so=group(so,scaled(gs[j],digits[j]));
  const k=add(x,neg(so[0]));
  ck(k<q,'first-coordinate residue');
  const low=digits3(k,r);
  for(let j=0;j<r;j++) so=group(so,scaled(gs[j],low[j]));
  ck(so[0]===x,'inversion first');
  const u=add(z,neg(so[1])), k2=pick(u);
  const t=digits3(K.neg(qm(K,k2,q/3)),r);
  for(let j=0;j<r;j++) coeff.push(low[j]+3*t[j]);
  const second=digits3(add(u,neg(k2)),m).slice(r);
  const coords=coeff.concat(other,second);
  let chk=[0,0];
  for(let j=0;j<m;j++)chk=group(chk,scaled(gs[j],coords[j]));
  for(let j=r;j<m;j++)chk=group(chk,[0,mul(basis[j],second[j-r])]);
  ck(chk[0]===x&&chk[1]===z,'cyclic coordinate recovery');
  return coords;
 }
 const Xs=S.map(encode), M=Array.from({length:2*m-r},(_,j)=>j<r?9:3), seen=new Set();
 for(let i=0;i<Xs.length;i++)for(let j=i;j<Xs.length;j++){
  let h=0;for(let k=0;k<M.length;k++)h=h*M[k]+(Xs[i][k]+Xs[j][k])%M[k];
  ck(!seen.has(h),'strong Sidon collision');seen.add(h);
 }
 console.log('tower-cyclic',r,s,'q^s=',N,'zero-dimension',udim,'size',S.length,'exact distinct unordered sums',seen.size);
}
for(const [r,s] of [[1,1],[1,2],[1,3],[1,4],[1,5],[1,6],[2,1],[2,2],[2,3],[3,1],[3,2]])run(r,s);

