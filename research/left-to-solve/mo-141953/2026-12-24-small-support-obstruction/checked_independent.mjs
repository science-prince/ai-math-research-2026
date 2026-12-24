
function independent(N) {
 const prime = new Uint8Array(N+2);prime.fill(1,2);
 for(let p=2;p*p<prime.length;p++)if(prime[p])for(let a=p*p;a<prime.length;a+=p)prime[a]=0;
 let ps=[];for(let i=2;i<prime.length;i++)if(prime[i])ps.push(i);
 const sp=new Uint32Array(N+2);
 for(const p of ps)for(let x=p;x<sp.length;x+=p)if(!sp[x])sp[x]=p;
 const seeds=new Uint32Array(N+1),left=new Float64Array(N+1);
 const packs=new Map(), counts={p:0,pp:0,roots:0,pairs:0,large:0,cross:0,crossPP:0,
      containsD:0,missingD:0,allOrders:0};
 function pow(a,d,n){let t=1;a%=n;while(d){if(d%2)t=t*a%n;d=Math.floor(d/2);a=a*a%n;}return t;}
 function supp(a){let h=[];while(a>1){const p=sp[a];if(!p)throw Error("missing lpf");h.push(p);do{a/=p;}while(a%p===0);}return h;}
 function ord(a,q){let ds=[];for(let i=1;i*i<=q-1;i++)if((q-1)%i===0){ds.push(i);if(i!==(q-1)/i)ds.push((q-1)/i);}ds.sort((x,y)=>x-y);for(const d of ds)if(pow(a,d,q)===1)return d;throw Error("order");}
 function gcd(a,b){while(a!==0){let r=b%a;b=a;a=r;}return b;}
 for(const p of ps){if(p>N)break;if(p%4!==1)continue;
   for(let x=p;x<=N;x*=p){if(seeds[x])throw Error("duplicate prime base");seeds[x]=p;left[x]=(x*x+1)/2;if(x===p)counts.p++;else counts.pp++;}
 }
 for(let a=1;2*a*a<N;a++)for(let b=a+1;a*a+b*b<=N;b+=2){
    const q=a*a+b*b;if(!prime[q])continue;
    const v=a*pow(b,q-2,q)%q;if((v*v+1)%q!==0)throw Error("Sophie identity");
    counts.roots++;
    for(const u of [v,q-v])for(let x=u;x<=N;x+=q)if(seeds[x]){
      let e=0;while(left[x]%q===0){left[x]/=q;e++;}
      if(!e)throw Error("duplicate root");
      let F=packs.get(x);if(!F){F=[];packs.set(x,F);}F.push([q,e]);
    }
 }
 if(counts.roots!==counts.p)throw Error("a prime missing in sum-of-two-squares enumeration");
 let digest=2166136261;
 function add(a){digest=Math.imul((digest^(a>>>0))>>>0,16777619)>>>0;digest=Math.imul((digest^Math.floor(a/4294967296))>>>0,16777619)>>>0;}
 const survivors=[];
 for(let x=5;x<=N;x+=4){
   const p=seeds[x];if(!p)continue;
   const F=(packs.get(x)??[]).sort((v,w)=>v[0]-w[0]);if(left[x]>1){if(left[x]<=N)throw Error("small cofactor");F.push([left[x],1]);counts.large++;}
   const S=[...new Set([...supp(x-1),...supp(x+1)])].sort((x,y)=>x-y);
   for(const [r,e] of F){
     counts.pairs++;
     const orders=S.map(q=>ord(r,q));
     const M=Math.max(...orders);
     let D=1;for(const d of orders)D=D/gcd(D,d)*d;
     if(D%2!==0||pow(r,D,p)!==p-1)continue;
     counts.cross++;
     if(p!==x)counts.crossPP++;
     if(orders.some(d=>M%d!==0)){counts.missingD++;continue;}
     counts.containsD++;if(M!==D)throw Error("order LCM disagreement");
     const missing=[];
     for(let d=1;d*d<=M;d++)if(M%d===0){
        if(!orders.includes(d))missing.push(d);
        if(d!==M/d&&!orders.includes(M/d))missing.push(M/d);
     }
     if(missing.length===0){counts.allOrders++;survivors.push([x,p,r,e,M,S,orders]);}
   }
   add(x);add(p);for(const [r,e] of F){add(r);add(e);}
 }
 return {N,counts,digest:digest.toString(16),survivors};
}
const N = Number(process.argv[2] ?? 5000000);
if (!Number.isSafeInteger(N) || N<10 || N>5000000) throw Error("bound outside validated replay");
console.log(JSON.stringify(independent(N)));
