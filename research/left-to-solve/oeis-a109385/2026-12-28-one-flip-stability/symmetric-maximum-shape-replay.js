'use strict';
const assert=require('node:assert/strict'),lim=600;
const C=Array.from({length:lim+1},()=>[]);
for(let i=0;i<=lim;i++){
  C[i][0]=C[i][i]=1n;
  for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
}
const cost=(n,a,b)=>C[n][b]*C[b][a];
function runs(mask,n){
  const g=[];
  for(let j=0;j<=n;j++)if(mask>>j&1){
    const a=j;while(j<n&&(mask>>(j+1)&1))j++;
    g.push([a,j]);
  }return g;
}
function direct(n,trace){
  const D=[],P=[];
  for(let k=0;k<=n;k++){
    D[k]=k?D[k-1]:0n;if(trace)P[k]=[-1];
    for(let a=0;a<=k;a++){
      const v=cost(n,a,k)+(a>=2?D[a-2]:0n);
      if(v>D[k]){D[k]=v;if(trace)P[k]=[a];}
      else if(trace&&v===D[k])P[k].push(a);
    }
  }
  function all(k){
    if(k<0)return [[]];
    return P[k].flatMap(a=>a<0?all(k-1):all(a-2).map(g=>[...g,[a,k]]));
  }
  return [D[n],trace?all(n):null];
}
function literal(n,g){return g.reduce((s,[a,b])=>s+cost(n,a,b),0n);}
function tail(n,k){
  if(k<0)return [0n,[]];
  const a=Math.ceil(k/2),[v,g]=tail(n,a-2);
  return [v+C[n][k]*C[k][Math.floor(k/2)],[...g,[a,k]]];
}
function closed(n){
  const w=Math.floor(n/3),a=Math.floor((n+1)/3),c=Math.floor((n+2)/3),b=a+w;
  assert.equal(a+w+c,n);
  const [lv,lg]=tail(n,a-2),[rv,rg]=tail(n,c-2);
  const g=[...lg,[a,b],...rg.map(([x,y])=>[n-y,n-x]).reverse()];
  return [lv+cost(n,a,b)+rv,g];
}
function key(g){return JSON.stringify(g);}
function allTails(k){
  if(k<0)return [[]];if(k===0)return [[[0,0]]];if(k===1)return [[[0,1]],[[1,1]]];
  const a=Math.ceil(k/2);return allTails(a-2).map(g=>[...g,[a,k]]);
}
function allClosed(n){
  const w=Math.floor(n/3),a=Math.floor((n+1)/3),c=Math.floor((n+2)/3),ret=new Set();
  for(const [x,y] of [[a,c],[c,a]])for(const L of allTails(x-2))for(const R of allTails(y-2))
    ret.add(key([...L,[x,x+w],...R.map(([a,b])=>[n-b,n-a]).reverse()]));
  return [...ret].sort();
}
const values=[];
let allProfiles=0,checkedProfileN=256,bridgeCount=0,profilesMulti=0,maxWidth=0,maxRuns=0;
for(let n=0;n<=lim;n++){
  const [best,G]=direct(n,n<=checkedProfileN),[pred,witness]=closed(n);
  assert.equal(best,pred);
  assert.equal(literal(n,witness),best);
  assert(witness.every(([a,b],i)=>a<=b&&(!i||witness[i-1][1]+2===a)));
  if(n<25)values.push(String(best));
  if(!G)continue;
  if(n<=12){
    const exp=[];
    for(let p=0;p<2<<n;p++){
      const x=runs(p,n),s=literal(n,x);
      assert(s<=best);if(s===best)exp.push(key(x));
    }
    assert.deepEqual(exp.sort(),G.map(key).sort());
  }
  assert(G.map(key).includes(key(witness)));
  if(n>=3)assert.deepEqual(G.map(key).sort(),allClosed(n));
  for(const g of G){
    assert.equal(literal(n,g),best);
    allProfiles++;if(g.length>1)profilesMulti++;
    maxRuns=Math.max(maxRuns,g.length);
    if(n<3)continue;
    assert(g[0][0]<=1);assert(g.at(-1)[1]>=n-1);
    const widths=g.map(([a,b])=>b-a),peak=widths.indexOf(Math.max(...widths));
    const [a,b]=g[peak],w=b-a,c=n-b;
    maxWidth=Math.max(maxWidth,w);
    assert(Math.max(a,w,c)-Math.min(a,w,c)<=1);
    assert.equal(cost(n,a,b),cost(n,Math.floor((n+1)/3),Math.floor((n+1)/3)+Math.floor(n/3)));
    for(let i=1;i<g.length;i++){
      const [a,b]=g[i-1],[x,y]=g[i];assert.equal(x,b+2);
      const l=widths[i-1],r=widths[i],u=b+1,v=n-u;
      if(i<=peak){
        assert(l<r);assert(r===u||r===u+1);
        assert(l===Math.floor((u-1)/2)||(u===2&&l===1));
      }else{
        assert(r<l);assert(l===v||l===v+1);
        assert(r===Math.floor((v-1)/2)||(v===2&&r===1));
      }
      assert(Math.max(l,r)>=2*Math.min(l,r));bridgeCount++;
    }
    for(let i=1;i<peak;i++)assert(Math.abs(g[i][0]-(g[i][1]-g[i][0]))<=1);
    for(let i=peak+1;i<g.length-1;i++)assert(Math.abs((n-g[i][1])-(g[i][1]-g[i][0]))<=1);
  }
}
const pairs=[];
for(let l=0;l<=240;l++)for(let r=Math.max(1,l);r<=4*l+15;r++){
  const s=Math.max(1,2*l-r),u=r+s,v=2*r;
  if((v-l)*s*(u+2)*(v+2)<=(l+1)*(r+1)*(s+2)*(v+2-l))pairs.push([l,r]);
}
assert.deepEqual(pairs,[[1,1],[1,2],[2,2],[2,3]]);
const finite=[];
for(const [l,r] of pairs)
  for(let s=Math.max(1,2*l-r);s<=8;s++)for(let v=2*r;v<=16;v++){
    const u=r+s;
    if((v-l)*s*(u+2)*(v+2)<=(l+1)*(r+1)*(s+2)*(v+2-l))
      finite.push([l,r,u,v]);
  }
assert.deepEqual(finite,[[1,1,2,2],[1,1,2,3],[1,1,3,2],[1,2,3,4],[2,2,4,4],[2,3,4,6]]);
console.log('symmetric formula vs direct exact DP',JSON.stringify({lim,checkedProfileN,allProfiles,profilesMulti,bridgeCount,maxWidth,maxRuns,values}));
console.log('transfer arithmetic boundary',JSON.stringify({pairs,finite}));
