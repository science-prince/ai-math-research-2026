const F=new Map(),V=new Map();
function fac(n,lo=2){let key=n+":"+lo;if(F.has(key))return F.get(key);let a=[];if(n===1)a=[[]];else if(n>=lo){a=[[n]];for(let d=lo;d*d<=n;d++)if(n%d===0)for(let x of fac(n/d,d))a.push([d,...x])}F.set(key,a);return a}
function coarse(x){let states=new Map([["",[]]]);
 for(let w of x){let nxt=new Map();for(let z of states.values()){for(let j=-1;j<z.length;j++){if(j>0&&z[j]===z[j-1])continue;let t=z.slice();if(j<0)t.push(w);else t[j]*=w;t.sort((a,b)=>a-b);nxt.set(t.join(","),t)}}states=nxt}
 return [...states.values()]}
function mu(x){let k=x.join(",");if(V.has(k))return V.get(k);let out=1n;if(x.length>1){out=0n;for(let y of coarse(x))if(y.length<x.length)out-=mu(y)}V.set(k,out);return out}
function fact(n){let a=1n;for(let i=2n;i<=BigInt(n);i++)a*=i;return a}
function arrangements(x){let m=new Map();for(let v of x)m.set(v,(m.get(v)||0)+1);let d=1n;for(let k of m.values())d*=fact(k);return fact(x.length)/d}
function products(x){let p=new Set([1]);for(let v of x)for(let q of [...p])p.add(q*v);return p}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function old(w,s){let t=s.reduce((a,b)=>a*b,1);while(true){let g=gcd(w,t);if(g===1)return w>1;w/=g}}
function check(n){
 let out=Array(8).fill(0n);
 for(let x of fac(n)){let m=mu(x),abs=m<0n?-m:m,cert=false,oldCert=false;
  out[0]++;out[1]+=abs;out[7]+=arrangements(x);
  for(let i=0;i<x.length;i++){let w=x[i],s=x.filter((_,j)=>j!==i),P=products(s);
    oldCert=oldCert||old(w,s);
    if([...P].every(z=>!P.has(w*z))){let e=arrangements(s)*(s.length%2?-1n:1n);if(e!==m)throw Error("formula "+[n,x,w,e,m]);cert=true}
  }
  if(oldCert){out[4]++;out[5]+=abs;if(!cert)throw Error("old not included")}
  if(cert){out[2]++;out[3]+=abs;if(!oldCert)out[6]++}
 }
 if(out[3]>out[7])throw Error("bound");
 return out
}

let Fib=[0n,1n];for(let i=2;i<40;i++)Fib.push(Fib[i-1]+Fib[i-2]);
for(let a=0;a<=9;a++){let vals=[];for(let d=0;d<=12;d++){let m=0n;for(let l of fac(2**a)){let x=[3,3*2**d,...l].sort((x,y)=>x-y);m+=mu(x)}let e=a===0?-1n:a===1?(d===0?1n:2n):a===2?(d===0?0n:-1n):0n;if(m!==e)throw Error([a,d,m,e]);vals.push(Number(m))}console.log("aggregate",a,JSON.stringify(vals))}
for(let a=0;a<=20;a++){let x=[...Array(a).fill(2),3,3].sort((x,y)=>x-y),m=mu(x),j=Math.floor(a/2),e=a%2?Fib[j+3]-1n:-(2n*Fib[j+1]-1n);if(m!==e)throw Error([a,m,e]);console.log("bottom",a,m.toString())}
let count=0;for(let s=0;s<=12;s++)for(let d=1;d<=10;d++){let x=[...Array(s).fill(2),3,3*2**d],m=mu(x),r=s-d-3,e=BigInt(s+1);for(let j=0;j<=Math.floor(r/2);j++)e+=BigInt(r-2*j+1)*Fib[j+1];if((s+1)%2)e=-e;if(m!==e)throw Error([s,d,m,e]);count++}
console.log(count+" generalized singleton values pass; d=1..10,s=0..12");