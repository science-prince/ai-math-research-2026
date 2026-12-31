// Independent exact finite-quotient audit of the periodic jump lemma.
const ck=(b,s)=>{if(!b)throw Error(s)};
const gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c}return a};
const lcm=(a,b)=>a/gcd(a,b)*b;
const mod=(x,m)=>(x%m+m)%m;
function finiteQuotient(types,P){
 const lifts=new Int32Array(P), labels=new Int32Array(P).fill(-1),groups=[];
 const pending=new Int32Array(P);
 for(let x0=0;x0<P;x0++)if(labels[x0]<0){
   let n=1,h=0,finite=true; const id=groups.length;pending[0]=x0;lifts[x0]=x0;labels[x0]=id;
   while(h<n){
     const x=pending[h++];
     for(const [d,q,r] of types){
       for(const s of [d,-d]){
         if((s>0?x%q:mod(x-d,q))!==r)continue;
         const dst=mod(x+s,P), val=lifts[x]+s;
         if(labels[dst]<0){labels[dst]=id;lifts[dst]=val;pending[n++]=dst;}
         else{ck(labels[dst]===id,"different pending classes");if(lifts[dst]!==val)finite=false}
       }
     }
   }
   groups.push({finite,rs:Array.from(pending.subarray(0,n))});
 }
 return {groups,lifts,labels};
}
let out={cases:0,residueVertices:0,finiteComponents:0,infiniteQuotientComponents:0,cutoffCases:0,finiteComponentsWithCutoff:0,maxFinite:0,maxLowComponentsInsideFinite:0,maxPeriod:0};
function test(types){
 const D=Math.max(...types.map(t=>t[0])),T=types.length,A=(T+2)*D,
 sorted=types.slice().sort((x,y)=>x[1]-y[1]), P=types.reduce((p,x)=>lcm(p,x[1]),1);
 out.cases++;out.residueVertices+=P;out.maxPeriod=Math.max(out.maxPeriod,P);
 let L=1,j=0;while(j<T&&sorted[j][1]<=A*L){L=lcm(L,sorted[j][1]);j++}
 ck(BigInt(L)<=BigInt(A)**((1n<<BigInt(j))-1n),"recursive lcm");
 if(j<T)out.cutoffCases++;
 const large=finiteQuotient(types,P),small=finiteQuotient(sorted.slice(0,j),L);
 for(const f of large.groups){
   if(!f.finite){out.infiniteQuotientComponents++;continue}
   out.finiteComponents++;if(j<T)out.finiteComponentsWithCutoff++;
   out.maxFinite=Math.max(out.maxFinite,f.rs.length);
   const lows=new Set();
   for(const x of f.rs){
     const v=large.lifts[x],r=mod(v,L),i=small.labels[r],diff=(v-small.lifts[r])/L;
     ck(small.groups[i].finite&&Number.isInteger(diff),"invalid lower lift");
     lows.add(i+":"+diff)
   }
   ck(lows.size<=T-j+1&&f.rs.length<=(T-j+1)*L,"explicit separated bound");
   out.maxLowComponentsInsideFinite=Math.max(out.maxLowComponentsInsideFinite,lows.size);
   // Independent BFS in actual Z, with no quotient: compare the entire finite lift.
   const root=f.rs[0],seen=new Set([root]),todo=[root];
   while(todo.length){
     const x=todo.pop();
     for(const [d,q,r] of types)for(const s of [d,-d])if(mod(s>0?x:x-d,q)===r&&!seen.has(x+s)){
       seen.add(x+s);todo.push(x+s);ck(seen.size<=f.rs.length,"unbounded actual BFS for finite class");
     }
   }
   ck(seen.size===f.rs.length&&f.rs.every(x=>seen.has(large.lifts[x])),"unequal actual finite lift")
 }
}
function run(){
 const a=[];
 for(let d=1;d<=2;d++)for(let q=1;q<=4;q++)for(let r=0;r<q;r++)a.push([d,q,r]);
 for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++)test([a[i],a[j],a[k]]);
 let seed=432, rand=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 let accepted=0;
 for(let tr=0;accepted<5000;tr++){
   const T=1+rand(6),v=[];let P=1;
   for(let i=0;i<T;i++){
     const q=i<T-1?1+rand(6):(tr%3===0?13+rand(40):1+rand(12));
     v.push([1+rand(4),q,rand(q)]);P=lcm(P,q)
   }
   if(P>4000)continue;test(v);accepted++
 }
 return {...out,exhaustive:1540,randomCases:accepted};
}

console.log(JSON.stringify(run(),null,2));
