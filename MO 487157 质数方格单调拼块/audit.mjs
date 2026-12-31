// Reproduce with Node >=18: node audit.mjs
"use strict";
const invariant = (b, m) => { if (!b) throw new Error(m); };
function* permutations(a,k=0) {
  if (k===a.length) { yield a; return; }
  for(let i=k;i<a.length;i++) {
    [a[k],a[i]]=[a[i],a[k]];
    yield* permutations(a,k+1);
    [a[k],a[i]]=[a[i],a[k]];
  }
}
const rev=w=>[...w].reverse().join("");
const comp=w=>[...w].map(b=>b==="0"?"1":"0").join("");
const wordOrbit=w=>new Set([w,rev(w),comp(w),rev(comp(w))]);

// Reconstruct every valid rank history from scratch, by filling each board
// diagonal with the restrictions of a candidate middle-layer permutation.
function orderAudit(n) {
  let permutationsChecked=0, diagonalAssignments=0, wrapChecks=0, complete=[];
  for (const pi of permutations(Array.from({length:n},(_,i)=>i))) {
    permutationsChecked++;
    const rank=Array(n);pi.forEach((k,i)=>rank[k]=i);
    const path=Array.from({length:n},()=>[]), seen = new Set();
    for(let h=0;h<=2*n-2;h++){
      let x=Math.max(0,h-n+1);
      for(const k of pi) if(k<=h&&h<k+n){
        const y=h-x;
        invariant(x>=0&&x<n&&y>=0&&y<n&&!seen.has(x*n+y),"square partition");
        seen.add(x*n+y);path[k].push([x++,y]);diagonalAssignments++;
      }
    }
    invariant(seen.size===n*n&&path.every(w=>w.length===n),"square coverage");
    const words=path.map((w,k)=>w.slice(1).map(([x,y],d)=>{
      const [a,b]=w[d],dx=x-a,dy=y-b;
      invariant(dx>=0&&dy>=0&&dx+dy===1,"monotone step");
      const l=(k+d+1)%n, invert=k<l?rank[k]>rank[l]:rank[l]>rank[k];
      invariant(dx===+invert,"middle rank comparator");
      return dx;
    }));
    for(let k=0;k<n;k++)for(let d=1;d<n;d++){
      invariant(words[k][d-1]===words[(k+d)%n][n-d-1],"cyclic equality");
      wrapChecks++;
    }
    const bits=words.map(w=>w.join(""));
    if(bits.every(w=>wordOrbit(bits[0]).has(w))) complete.push({pi:[...pi],word:bits[0]});
  }
  invariant(complete.length===2&&complete.every(({word})=>/^0+$|^1+$/.test(word)),"bars only");
  return {n, permutationsChecked,diagonalAssignments,wrapChecks,complete};
}

const mod=(x,p)=>(x%p+p)%p;
function choose(n,k){let z=1;for(let j=1;j<=k;j++)z=z*(n-j+1)/j;return z;}
function translated(a,p){
  const r=a.length-1, b=Array(a.length).fill(0);
  for(let i=0;i<=r;i++) for(let j=0;j<=i;j++) b[j]=mod(b[j]+a[i]*choose(i,j),p);
  return [b.findIndex(x=>x!==0),b];
}
function divide(a,p){
  let b=a.map(x=>mod(x,p)), d=0;
  while(b.length>1){
    const q=Array(b.length-1);q[q.length-1]=b[b.length-1];
    for(let j=q.length-1;j>=1;j--)q[j-1]=mod(b[j]+q[j],p);
    if(mod(b[0]+q[0],p)!==0)break;
    b=q;d++;
  }
  return [d,mod(b.reduce((u,v)=>u+v,0),p)];
}
function hist(a){
  const lo=Math.min(...a), h=Array(Math.max(...a)-lo+1).fill(0);
  for(const v of a) h[v-lo]++;
  return h;
}
const ds=[
  ([x,y])=>[x,y], ([x,y])=>[y,x], ([x,y])=>[-x,-y], ([x,y])=>[-y,-x],
  ([x,y])=>[x,-y], ([x,y])=>[-x,y], ([x,y])=>[-y,x], ([x,y])=>[y,-x]
];
const same=(a,b)=>a.toString()===b.toString();
function projectionAudit(p){
  const Q=Array(p).fill(1);
  const square=Array.from({length:p*p},(_,k)=>[Math.floor(k/p),k%p]);
  const H=Array.from({length:2*p-1},(_,i)=>Math.min(i+1,2*p-1-i));
  invariant(same(hist(square.map(([a,b])=>a+b)),H),"board plus profile");
  invariant(same(hist(square.map(([a,b])=>a-b)),H),"board minus profile");
  let wordsChecked=0,orientationChecks=0;const profiles=new Map(),frequencies={};
  for(let mask=1;mask<(1<<(p-1))-1;mask++){
    let x=0,y=0, path=[[0,0]];
    for(let i=0;i<p-1;i++){if(mask>>i&1)x++;else y++;path.push([x,y]);}
    const h=hist(path.map(([a,b])=>a+b)), g=hist(path.map(([a,b])=>a-b)), gr=[...g].reverse();
    invariant(same(h,Q)&&g.length<=p-1&&g.length>=2&&g.every(a=>a>0&&a<p),"profile range");
    let key=g.join(","), d=profiles.get(key);
    if(d===undefined){
      const [u,a]=translated(g,p),[v,b]=translated(gr,p),[d1,l1]=divide(g,p),[d2,l2]=divide(gr,p);
      invariant(u===v&&u===d1&&u===d2&&u>=1&&u<=p-2,"root multiplicity");
      invariant(l1===a[u]&&l2===b[u]&&b[u]===mod((u%2?-1:1)*a[u],p),"reverse sign");
      const feasible=[];
      for(let n=1;n<p;n++){
        let m=0;for(let c=0;c<=n;c++)if(mod(n-c+(u%2?-c:c),p)===0)m++;
        feasible.push(m);
      }
      invariant(feasible.every((m,k)=>m*feasible[p-2-k]===0),"mixed orientation count");
      d=u;profiles.set(key,u);
    }
    // Direct D4 transport check, including both projected signs and normalization.
    for(let j=0;j<8;j++){
      const f=path.map(ds[j]), a=hist(f.map(([s,t])=>s+t)),b=hist(f.map(([s,t])=>s-t));
      if(j<4) invariant(same(a,Q)&&(same(b,g)||same(b,gr)),"preserving family");
      else invariant(same(b,Q)&&(same(a,g)||same(a,gr)),"swapping family");
      orientationChecks++;
    }
    frequencies[d]=(frequencies[d]??0)+1;wordsChecked++;
  }
  return {p,wordsChecked,distinctProfiles:profiles.size,orientationChecks,frequencies};
}
for(const n of [3,5,7,9]) console.log("order",JSON.stringify(orderAudit(n)));
for(const p of [3,5,7,11,13,17,19]) console.log("projections",JSON.stringify(projectionAudit(p)));
