console.log(JSON.stringify((()=>{
const F=new Map(),C=new Map(),V=new Map();
function fac(n,lo=2){let key=n+":"+lo;if(F.has(key))return F.get(key);let a=[];if(n===1)a=[[]];else if(n>=lo){a=[[n]];for(let d=lo;d*d<=n;d++)if(n%d===0)for(let x of fac(n/d,d))a.push([d,...x])}F.set(key,a);return a}
function coarse(x){let key=x.join(",");if(C.has(key))return C.get(key);let states=new Map([["",[]]]);
 for(let w of x){let nxt=new Map();for(let z of states.values()){for(let j=-1;j<z.length;j++){if(j>0&&z[j]===z[j-1])continue;let t=z.slice();if(j<0)t.push(w);else t[j]*=w;t.sort((a,b)=>a-b);nxt.set(t.join(","),t)}}states=nxt}
 let out=[...states.values()];C.set(key,out);return out}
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
let t=Array(8).fill(0n);for(let n=2;n<=1000;n++)check(n).forEach((v,i)=>t[i]+=v);
let log=[["n2..1000 aggregate",t.map(String)]];
for(let n of [512,4096,65536,262144,2592,15552,10800,64800]){log.push([n,check(n).map(String)])}
log.push(["example",mu([4,8,16]).toString(),coarse([4,8,16]).length]);
return log;
})(),null,2));
