"use strict";
// Independent Lagrange coefficient evaluator + direct signed product recurrence.
const K=13, Q=238448270253n;
function check(x){if(!x)throw Error("exact check");}
function C(n,k){let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-j+1)/BigInt(j);return a;}
function f4(k){
 if(!k)return 1n;
 let z=0n;
 for(let i=0;i<k;i++){
  const j=k-1-i;
  z+=(j%2?-1n:1n)*C(3*k,i)*(1n<<BigInt(i))*C(k+j-1,j);
 }
 check((2n*z)%BigInt(k)===0n);
 return 2n*z/BigInt(k);
}
const b=Array.from({length:K+1},(_,i)=>f4(i));
const memo=new Map();
function part(n,k){
 if(n===0)return 1n;if(n<0||k===0)return 0n;
 const key=n+":"+k;
 if(!memo.has(key))memo.set(key,part(n,k-1)+part(n-k,k));
 return memo.get(key);
}
const pe=Array.from({length:K+1},(_,i)=>part(i,i));
const Four=i=>4n**BigInt(i), abs=a=>a<0n?-a:a;
const env=b.map((_,k)=>b.slice(0,k+1).reduce((z,v,j)=>z+abs(v)*Four(k-j)*pe[k-j],0n));
check(env.every((x,k)=>x<5187n*Four(k)));
check(env.slice(0,13).every((x,k)=>x<2334n*Four(k)));
const mn=[null,null],mx=[null,null];let patterns=0;
const signs=[1n,-1n],Ds=[1,5,7,11,13];
for(let a=0;a<243;a++){
 let v=a, P=Array(K+1).fill(0n);
 P[0]=1n;
 for(const r of Ds){
  const e=v%3-1;v=Math.floor(v/3);
  if(e>0){for(let n=K;n>=r;n--)P[n]-=P[n-r];}
  else if(e<0){for(let n=r;n<=K;n++)P[n]+=P[n-r];}
 }
 for(const [i,s] of signs.entries()){
  let h=0n;for(let k=0;k<=K;k++)h+=s**BigInt(k+1)*b[k]*Four(K-k)*P[K-k];
  if(mn[i]===null||mn[i]>h)mn[i]=h;
  if(mx[i]===null||mx[i]<h)mx[i]=h;
 }
 patterns++;
}
check(patterns===243&&mn.every(x=>x>=0n));
const lo=6201n;
check(lo**3n<Q&&9999n*lo>5188n*10000n);
check(5187n*Q<5188n*(Q-1n)&&2334n*Q<2335n*(Q-1n));
check((Q-1n)*10000n < 10001n*(Q-2n));
check(10000n*(Q-2n)*Q > 9999n*(Q-1n)*(Q+1n));
const ceil=(a,b)=>(a+b-1n)/b;
const pair=(k,a,b,ratio)=>{
 const D=1n<<BigInt(2*k-1);
 const dn=10000n*a*b;
 const nu=D*(10001n*b+10000n*a*ratio);
 check(nu<dn);
 return ceil(nu*1000000n,dn);
}
const ppm=[pair(6,lo,Q,5188n),pair(12,lo**2n,Q,5188n),pair(13,lo**2n,Q**2n,2335n)];
for(let x of [
 ["b",...b],["partition",...pe],["envelope_numerators",...env],
 ["h13_4^13_minmax",mn[0],mx[0],mn[1],mx[1],"patterns",patterns,"per_sign"],
 ["strict_upper_ratio_ppm_ceil",...ppm],["EXIT: exact arithmetic assertions passed"]
])console.log(x.map(String).join(" "));
