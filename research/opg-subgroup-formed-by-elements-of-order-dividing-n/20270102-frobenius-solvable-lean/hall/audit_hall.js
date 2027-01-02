// Independent binary power computation and full right-coset counts.
'use strict';
const assert = require('node:assert/strict');
const dv = n => [...Array(n).keys()].map(x=>x+1).filter(x=>n%x===0);
const gcd = (a,b) => b===0?a:gcd(b,a%b);
function ipow(a,n,m){let x=1;for(let i=0;i<n;i++)x=x*a%m;return x;}
function unit(p,n){return [...Array(p).keys()].slice(1).find(x=>ipow(x,n,p)===1&&dv(n).slice(0,-1).every(k=>ipow(x,k,p)!==1));}
const Z = n=>[n,(x,y)=>(x+y)%n];
const aff = (p,q,s)=>[p*q,(x,y)=>p*((Math.floor(x/p)+Math.floor(y/p))%q)+
  (x%p+ipow(s,Math.floor(x/p),p)*(y%p))%p];
const actAff=(p,s)=>(k,x)=>p*Math.floor(x/p)+ipow(s,k,p)*(x%p)%p;
function pol(a,b){
 let z=0;for(let i=0;i<3;i++)for(let j=0;j<3;j++)if((a>>i&1)&&(b>>j&1))z^=1<<(i+j);
 for(let i=5;i>=3;i--)if(z>>i&1)z^=11<<(i-3);
 return z;
}
const pp=[1];for(let i=0;i<6;i++)pp.push(pol(pp.at(-1),2));
const quaternion=[[0,1,2,3],[1,4,3,6],[2,7,4,1],[3,2,5,4]];
const groupQ=(a,b)=>quaternion[a%4][b%4]^((a&4)^(b&4));
const cases=[
 ['C25:C4',Z(25),Z(4),(k,x)=>ipow(7,k,25)*x%25],
 ['Q8:C3',[8,groupQ],Z(3),(k,x)=>(x&4)^(x%4>0?1+(x%4+k-1)%3:0)],
 ['C2^3:C7',[8,(a,b)=>a^b],Z(7),(k,x)=>pol(pp[k],x)],
 ['AΓL1(8)',[8,(a,b)=>a^b],aff(7,3,2),(k,x)=>{
   const j=Math.floor(k/7);for(let i=0;i<j;i++)x=pol(x,x);return pol(pp[k%7],x);
 }],
 ['C2^7:C7',[128,(a,b)=>a^b],Z(7),(k,x)=>{
   let y=0;for(let j=0;j<7;j++)if(x>>j&1)y|=1<<((j+k)%7);return y;
 }],
];
for(const [p,q,k] of [[7,3,2],[13,3,4],[31,5,6],[7,2,3]])
 cases.push([`(C${p}:C${q}):C${k}`,aff(p,q,unit(p,q)),Z(k),actAff(p,unit(p,k))]);
function pow(m,a,j){
 let z=0;for(;j>0;j>>=1){if(j&1)z=m(z,a);a=m(a,a);}return z;
}
let elems=0,divisors=0,fibres=0,strict=0,equality=0;
for(const [name,[B,bmul],[K,kmul],aut] of cases){
 const gmul=(x,y)=>B*kmul(Math.floor(x/B),Math.floor(y/B))+bmul(x%B,aut(Math.floor(x/B),y%B));
 const N=B*K;
 elems+=N;
 for(const n of dv(N)){
  divisors++;
  const m=gcd(B,n), r=gcd(K,n);
  let rt=0,criterion=true,ks=0;
  for(let k=0;k<K;k++){
   let actual=0,cent=0,cm=0;
   for(let b=0;b<B;b++){
    if(pow(gmul,k*B+b,n)===0)actual++;
    if(aut(k,b)===b){cent++;if(pow(bmul,b,m)===0)cm++;}
   }
   if(pow(kmul,k,r)!==0){assert.equal(actual,0);continue;}
   ks++;fibres++;rt+=actual;strict+=Number(actual>m);
   assert.equal(B%cent,0);
   const z=B/cent;
   assert.equal(actual,z*cm);
   const g=gcd(z,B/m);
   assert.equal(z*gcd(m,cent),m*g);
   assert(actual>=m*g&&actual%m===0);
   criterion=criterion&&g===1&&cm===gcd(m,cent);
  }
  assert.equal(rt===n,criterion&&ks===r);
  equality+=Number(rt===n);
 }
 console.log('checked',name,'group order',N);
}
console.log('EXIT0 binary-power group elements',elems,'exponents',divisors,'fibres',fibres,'strict fibres',strict,'equal cases',equality);
function local(name,N,B,Q,gm,pi,lift,qm) {
 let total=0,mixed=0;
 for(const n of dv(N))for(let k=0;k<Q;k++)if(pow(qm,k,n)===0){
  let d=1;while(pow(qm,k,d)!==0)d++;
  let nr=n;while(gcd(nr,B.length)!==1)nr/=gcd(nr,B.length);
  const np=n/nr,cyc=Array.from({length:d},(_,j)=>pow(qm,k,j));
  const parts=cyc.flatMap(u=>cyc.filter(v=>pow(qm,u,np)===0&&pow(qm,v,nr)===0&&qm(u,v)===k).map(v=>[u,v]));
  assert.equal(parts.length,1);
  const [u,v]=parts[0], z=lift(v);
  const cent=B.filter(b=>gm(b,z)===gm(z,b)).length;
  let a=0,b=0;
  for(let x=0;x<N;x++){
   if(pi(x)===k&&pow(gm,x,n)===0)a++;
   if(pi(x)===u&&gm(x,z)===gm(z,x)&&pow(gm,x,np)===0)b++;
  }
  assert.equal(a,(B.length/cent)*b);mixed++;
  if(gcd(B.length,d)!==1)continue;
  const x=lift(k);assert.equal(pi(x),k);assert.equal(pow(gm,x,d),0);
  const t=gcd(n,B.length);
  const C=B.filter(b=>gm(b,x)===gm(x,b));
  const actual=[...Array(N).keys()].filter(y=>pi(y)===k&&pow(gm,y,n)===0).length;
  assert.equal(actual,(B.length/C.length)*C.filter(b=>pow(gm,b,t)===0).length);
  total++;
 }
 console.log('non-Hall local',name,total,'mixed centralizer compares',mixed);
}
local('Q8:C6',48,[...Array(8).keys()],6,
 (x,y)=>8*((Math.floor(x/8)+Math.floor(y/8))%6)+groupQ(x%8,(y&4)^((y%4)>0?1+(y%4+Math.floor(x/8)-1)%3:0)),
 x=>Math.floor(x/8), k=>8*k, (a,b)=>(a+b)%6);
local('nonsplit Q8×C3 over central C2',24,[0,4],12,
 (x,y)=>8*((Math.floor(x/8)+Math.floor(y/8))%3)+groupQ(x%8,y%8),
 x=>4*Math.floor(x/8)+x%4, k=>8*Math.floor(k/4)+k%4,
 (j,k)=>4*((Math.floor(j/4)+Math.floor(k/4))%3)+((j%4)^(k%4)));
console.log('EXIT0 coprime-element localization');
