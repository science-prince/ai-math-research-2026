"use strict";
const assert=require("node:assert/strict");
const pc=n=>{let z=0;for(;n;n&=n-1)z++;return z;};
const V=n=>Array.from({length:n},(_,i)=>i);
const pairs=n=>V(n).flatMap(i=>V(n).slice(i+1).map(j=>[i,j]));
let free=0,degCases=0;
for(const n of [3,4,5,6,7]){
 const E=pairs(n), bits=V(n).map(()=>V(n).map(()=>0)), tri=[];
 E.forEach(([u,v],i)=>bits[u][v]=bits[v][u]=1<<i);
 for(let a=0;a<n;a++) for(let b=a+1;b<n;b++) for(let c=b+1;c<n;c++)
  tri.push(bits[a][b]|bits[a][c]|bits[b][c]);
 for(let g=0;g<2**E.length;g++){
  if(tri.some(x=>(x&g)===x))continue; free++;
  const ds=V(n).map(v=>V(n).filter(u=>(bits[u][v]&g)!==0).length);
  for(const [u,v] of E)if(g&bits[u][v]){assert(ds[u]+ds[v]<=n);degCases++;}
 }
}
console.log({triangleFreeGraphs:free,edgeDegreeChecks:degCases});

function hasAnyExtension(h,ls,uu,edges){
  const UL=Array(uu.length).fill(-1);
  function ul(i){
    if(i===UL.length){
      for(let l=0;l<ls.length;l++){
        let a=ls[l];
        for(let u=0;u<UL.length;u++)if(edges&(1<<(u*ls.length+l)))a&=~(1<<UL[u]);
        if(!a)return false;
      }
      return true;
    }
    for(let j=0;j<h;j++)if(uu[i]&(1<<j)){UL[i]=j;if(ul(i+1))return true;}
    return false;
  }
  return ul(0);
}
let lists=0,blocked=0,sharp=0;
for(const h of [2,3,4])for(const nU of [1,2])for(const nL of [1,2,3]){
  const full=(1<<h)-1, choices=(1<<(h-1))-1;
  function ask(ls){
    if(ls.length<nL){for(let v=1;v<=full;v++)ask([...ls,v]);return;}
    for(let tag=0;tag<(1<<nU);tag++){
      const us=V(nU).map(i=>tag&(1<<i)?choices:full);
      for(let e=0;e<(1<<(nL*nU));e++){
        lists++;
        if(hasAnyExtension(h,ls,us,e))continue;
        blocked++;
        for(let c=0;c<h-1;c++)assert(ls.some((L,i)=>L===(1<<c)&&V(nU).some(u=>e&(1<<(u*nL+i)))));
        assert(nL+nU>=h);
        if(nL+nU===h){ 
          sharp++;
          assert(nU===1 && nL===h-1 && tag===1 && e===(1<<nL)-1);
          assert(ls.reduce((a,L)=>a|L,0)===choices);
        }
      }
    }
  }
  ask([]);
}
console.log({listFixtures:lists,listBlocked:blocked,equalityCrowns:sharp});

function pairColors(t,P){
  const old=V(t).map((x)=>x===P[1]?P[0]:x);
  const labels=[...new Set(old)];
  return old.map(x=>labels.indexOf(x));
}
let listLookups=0,minimal=0,stars=0;
for(let t=3;t<=8;t++){
  const Vt=V(t), P=pairs(t);
  for(const Pair of P){
    const c=pairColors(t,Pair);
    for(let z=0;z<t;z++){
      const avail=[...new Set(c)].filter(label=>!Vt.some(v=>v!==z&&c[v]===label));
      assert.equal(avail.length===0,Pair.includes(z));
      listLookups++;
    }
  }
  if(t<=5) for(let fm=1;fm<(1<<P.length);fm++){
    const F=P.filter((_,i)=>(fm>>i)&1);
    for(let k=1;k<(1<<t);k++){
      const M=Vt.filter((_,i)=>(k>>i)&1);
      if(!F.every(R=>R.some(z=>M.includes(z))))continue;
      const cert=M.every(z=>F.some(R=>R.filter(u=>M.includes(u)).join(",")===String(z)));
      const isMinimal=M.every(z=>!F.every(R=>R.some(u=>u!==z&&M.includes(u))));
      assert.equal(cert,isMinimal);
      if(cert){minimal++; assert(M.length<t);}
    }
  }
  if(t>=4) for(let z=0;z<t;z++)
    for(let l=1;l<(1<<(t-1));l++){
      const M=Vt.filter(v=>v!==z);
      const leaf=M.filter((_,i)=>(l>>i)&1);
      for(const p of M.filter(u=>!leaf.includes(u))){
        const c=pairColors(t,[z,p]);
        const avail=[...new Set(c)].filter(label=>!M.some(v=>c[v]===label));
        assert.equal(avail.length,0);
        assert(leaf.every(u=>c[u]!==c[z]));
        stars++;
      }
    }
}
console.log({crownPairLists:listLookups,minimalCoverFamilies:minimal,starApexFixtures:stars});
