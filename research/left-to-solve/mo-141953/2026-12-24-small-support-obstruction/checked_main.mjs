
function general(N){
 const spf=new Uint32Array(N+2);
 const primes=[];
 for(let i=2;i<spf.length;i++){
  if(!spf[i]){spf[i]=i;primes.push(i);}
  for(const q of primes){let v=q*i;if(q>spf[i]||v>=spf.length)break;spf[v]=q;}
 }
 const s=new Float64Array(N+1), pbase=new Map(), sf=new Map(); const cnt={};
 const inc=(k)=>cnt[k]=(cnt[k]??0)+1;
 function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
 function modpow(a,d,m){a%=m;let b=1%m;while(d){if(d%2)b=b*a%m;a=a*a%m;d=Math.floor(d/2);}return b;}
 function bmodpow(a,d,m){a%=m;let b=1n%m;while(d){if(d%2)b=b*a%m;a=a*a%m;d=Math.floor(d/2);}return b;}
 function pf(n){let F=[];while(n>1){const q=spf[n];F.push(q);do{n/=q;}while(n%q===0);}return F;}
 function ord(a,q){let d=q-1;for(const l of pf(d))while(d%l===0&&modpow(a,d/l,q)===1)d/=l;return d;}
 function fullSupport(a,d,F,sgn){
  let m=1n; const A=BigInt(a);
  for(const l of F){const L=BigInt(l);let v=L;
    if(bmodpow(A,d,v)!==(sgn===1?v-1n:1n))return false;
    while(bmodpow(A,d,v*L)===(sgn===1?v*L-1n:1n)) v*=L;
    m*=v;
  }
  const k=m-BigInt(sgn);
  let t=1n,u=A;
  while(d){
    if(d%2){t*=u;if(t>k)return false;}
    d=Math.floor(d/2);if(d){u*=u;if(u>k)u=k+1n;}
  }
  return t===k;
 }
 for(const p of primes){
   if(p>N||p%4!==1)continue;
   inc("primes");
   for(let x=p;x<=N;x*=p){
     if(x!==p){pbase.set(x,p);inc("properPowers");}
     s[x]=(x*x+1)/2;
     if(x>N/p)break;
   }
 }
 for(const r of primes){
   if(r>N||r%4!==1)continue;
   let v=2;while(modpow(v,(r-1)/2,r)!==r-1)v++;
   let a=modpow(v,(r-1)/4,r);
   if((a*a+1)%r!==0||a===0)throw Error("nonresidue certificate");
   for(const h of [a,r-a])for(let x=h;x<=N;x+=r){
     if(!s[x])continue;
     let e=0; do{s[x]/=r;e++;}while(s[x]%r===0);
     if(!Number.isSafeInteger(s[x]))throw Error("root sieve");
     let f=sf.get(x);if(!f){f=[];sf.set(x,f);} f.push([r,e]);
   }
 }
 const matches=[], closer=[], near=[], max=[];
 let digest=2166136261;
 function adddigest(a){digest=Math.imul((digest^(a>>>0))>>>0,16777619)>>>0;digest=Math.imul((digest^Math.floor(a/4294967296))>>>0,16777619)>>>0;}
 for(let x=5;x<=N;x+=4){
   if(!s[x])continue;
   const p=pbase.get(x)??x;
   if(spf[p]!==p)throw Error("not a prime power seed");
   const F=sf.get(x)??[];
   if(s[x]>1){if(s[x]<=N)throw Error("left factor");F.push([s[x],1]);inc("largeResidual");}
   let v=1;for(const [r,e] of F)for(let i=0;i<e;i++)v*=r;
   if(v!==(x*x+1)/2)throw Error("replay pr fact");
   const S=[...new Set([...pf(x-1),...pf(x+1)])].sort((a,b)=>a-b);
   for(const [r,e] of F){
     inc("pairs");if(x!==p)inc("properSeedPairs");
     const orders=S.map(l=>ord(r,l));
     let D=1;for(const d of orders)D=D/gcd(D,d)*d;
     if(!Number.isSafeInteger(D))throw Error("lcm overflow");
     cnt.maxD=Math.max(cnt.maxD??0,D);
     if(D%2||modpow(r,D,p)!==p-1)continue;
     inc("reciprocal");
     if(x!==p)inc("properSeedReciprocal");
     if(D===2)inc("primePartnerReciprocal");
     if(!orders.includes(D))inc("missingMax");
     else if(max.length<25)max.push([x,p,r,e,D,S,orders]);
     let absent=[];
     if(!orders.includes(D))absent.push(D);else{
       for(let i=1;i<=D/i;i++)if(D%i===0){
         if(!orders.includes(i))absent.push(i);
         if(i!==D/i&&!orders.includes(D/i))absent.push(D/i);
       }
     }
     if(absent.length===0){inc("completeOrderSpectrum");if(near.length<25)near.push([x,p,r,e,D,S,orders]);}
     if(!fullSupport(r,D,S,-1))continue;
     inc("minusMatch");
     const C=F.filter(z=>z[0]!==r).map(z=>z[0]);
     const plus=fullSupport(r,D,[2,p,...C],1);
     matches.push([x,p,r,e,D,S,orders,plus]);
     if(plus)inc("fullMatch");
   }
   adddigest(x);adddigest(p);for(const [r,e] of F){adddigest(r);adddigest(e);}
 }
 return {N,cnt,matches,near,max,digest:digest.toString(16)};
}

const N = Number(process.argv[2] ?? 5000000);
if (!Number.isSafeInteger(N) || N<10 || N>5000000) throw Error("bound outside validated replay");
console.log(JSON.stringify(general(N)));
