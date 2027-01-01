#!/usr/bin/env node
'use strict';
// Order-nine TT3 packings whose leave is a spanning 2-factor (a Hamiltonian cycle if possible).
const assert=require('node:assert/strict');
const L=Array.from({length:10},(_,n)=>Array.from({length:n},(_,i)=>i));
const EP=L.map(V=>V.flatMap(a=>V.slice(a+1).map(b=>[a,b])));
const POW=Array.from({length:40},(_,i)=>2**i);
const P=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24};
const idx=x=>31-Math.clz32(x);
const known=[1,1,1,2,4,12,56,456,6880,191536];
function decode(n,code){
 const rows=new Uint16Array(n), pairs=EP[n];
 for(let j=0;j<pairs.length;j++){
   const [u,v]=pairs[j];
   if(Math.floor(code/POW[j])%2)rows[u]|=1<<v;else rows[v]|=1<<u;
 }
 return rows;
}
function canon(t){
 const n=t.length,pairs=EP[n], D=n+1, buckets=new Array(n).fill(0);
 for(const v of L[n])buckets[P(t[v])]|=1<<v;
 function refine(v){
   while(true){
     const h=[];
     for(const q of v){
       if(!(q&(q-1))){h.push(q);continue;}
       const z=new Map();
       for(let b=q;b;b&=b-1){
         const w=b&-b, a=idx(w);let k=0;
         for(const r of v)k=k*D+P(t[a]&r);
         z.set(k,(z.get(k)||0)|w);
       }
       for(const k of Array.from(z.keys()).sort((a,b)=>a-b))h.push(z.get(k));
     }
     if(h.length===v.length)return h;
     v=h;
   }
 }
 let best=Infinity;
 function f(part){
   part=refine(part);
   if(part.length===n){
      const w=part.map(idx);
      let u=0;
      for(let j=0;j<pairs.length;j++){const [a,b]=pairs[j];if(t[w[a]]&(1<<w[b]))u+=POW[j];}
      if(u<best)best=u;
      return;
   }
   let loc=-1,c=n+1;
   for(let j=0;j<part.length;j++){
     const m=part[j],d=P(m);
     if(d>1&&d<c){loc=j;c=d;}
   }
   for(let T=part[loc];T;T&=T-1){
      const q=T&-T;
      f(part.slice(0,loc).concat([q,part[loc]^q],part.slice(loc+1)));
   }
 }
 f(buckets.filter(x=>x));
 return best;
}
function next(n,D){
 const out=new Set();
 for(const u of D){
   const row=decode(n,u);
   for(let x=0;x<(1<<n);x++){
      const g=new Uint16Array(n+1);
      g[n]=x;
      for(let j=0;j<n;j++)g[j]=row[j]|(((x>>j&1)^1)<<n);
      out.add(canon(g));
   }
 }
 return out;
}
const n=9, E=EP[n], ID=Array.from({length:n},()=>new Int8Array(n).fill(-1)), ALLLO=-1, ALLHI=(1<<(E.length-32))-1;
const EDGE=E.map(([u,v],i)=>[i<32?1<<i:0,i>=32?1<<(i-32):0]);
for(let i=0;i<E.length;i++){const [u,v]=E[i];ID[u][v]=ID[v][u]=i;}
const TRI=[];
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  const i=ID[a][b],j=ID[a][c],k=ID[b][c];
  TRI.push({a,b,c,ids:[i,j,k],lo:EDGE[i][0]|EDGE[j][0]|EDGE[k][0],hi:EDGE[i][1]|EDGE[j][1]|EDGE[k][1]});
}

const CASES=[{"code":127959556,"twin":127959556,"missing":3,"solves":3456,"pairs":[[464,464],[464,472],[472,472]]},{"code":127959813,"twin":43077632516,"missing":3,"solves":3312,"pairs":[[464,464],[464,472],[472,472]]},{"code":1008829450,"twin":36570169860,"missing":3,"solves":3168,"pairs":[[480,480],[480,496],[496,496]]},{"code":1008829704,"twin":9726624260,"missing":3,"solves":3312,"pairs":[[480,480],[480,496],[496,496]]},{"code":8969573381,"twin":25958617636,"missing":10,"solves":864,"pairs":[[336,336],[336,338],[336,344],[336,346],[338,338],[338,344],[338,346],[344,344],[344,346],[346,346]]},{"code":9726624517,"twin":43958502664,"missing":3,"solves":3168,"pairs":[[480,480],[480,488],[488,488]]},{"code":36570170117,"twin":43958502410,"missing":3,"solves":3024,"pairs":[[480,480],[480,488],[488,488]]},{"code":43077632773,"twin":43077632773,"missing":3,"solves":3168,"pairs":[[464,464],[464,472],[472,472]]},{"code":11477812656,"twin":50591762964,"missing":10,"solves":864,"pairs":[[352,352],[352,353],[352,368],[352,369],[353,353],[353,368],[353,369],[368,368],[368,369],[369,369]]},{"code":26642552105,"twin":65527658501,"missing":10,"solves":864,"pairs":[[424,424],[424,440],[424,488],[424,504],[440,440],[440,488],[440,504],[488,488],[488,504],[504,504]]},{"code":10672505866,"twin":37516051720,"missing":3,"solves":3024,"pairs":[[480,480],[480,496],[496,496]]},{"code":37516051466,"twin":37516051466,"missing":3,"solves":2880,"pairs":[[480,480],[480,496],[496,496]]},{"code":1327532744,"twin":60284375330,"missing":10,"solves":864,"pairs":[[400,400],[400,401],[400,408],[400,409],[401,401],[401,408],[401,409],[408,408],[408,409],[409,409]]},{"code":10672506120,"twin":10672506120,"missing":3,"solves":3168,"pairs":[[480,480],[480,496],[496,496]]},{"code":1157161475,"twin":35518882114,"missing":10,"solves":864,"pairs":[[392,392],[392,394],[392,396],[392,398],[394,394],[394,396],[394,398],[396,396],[396,398],[398,398]]},{"code":35549389637,"twin":43020742659,"missing":10,"solves":864,"pairs":[[368,368],[368,376],[368,496],[368,504],[376,376],[376,496],[376,504],[496,496],[496,504],[504,504]]},{"code":51405589785,"twin":65970210160,"missing":10,"solves":864,"pairs":[[456,456],[456,472],[456,488],[456,504],[472,472],[472,488],[472,504],[488,488],[488,504],[504,504]]},{"code":43075536608,"twin":60454900517,"missing":10,"solves":864,"pairs":[[448,448],[448,449],[448,456],[448,457],[449,449],[449,456],[449,457],[456,456],[456,457],[457,457]]}];
const shapes={
 '9':[[0,1,2,3,4,5,6,7,8]],
 '3+6':[[0,1,2],[3,4,5,6,7,8]],
 '3+3+3':[[0,1,2],[3,4,5],[6,7,8]],
 '4+5':[[0,1,2,3],[4,5,6,7,8]]
};
function pattern(shape){
 const old=shapes[shape].flatMap(C=>C.map((a,j)=>[a,C[(j+1)%C.length]])),keys=new Set(old.map(([a,b])=>ID[a][b]));
 assert.equal(keys.size,9);
 let l=ALLLO,h=ALLHI;
 for(const i of keys){l^=EDGE[i][0];h^=EDGE[i][1];}
 const incidence=E.map((_,i)=>TRI.filter(t=>t.ids.includes(i)&&!t.ids.some(j=>keys.has(j))));
 const packs=[],current=[];
 function cover(l,h){
   if(!l&&!h){assert.equal(current.length,9);packs.push(current.map(({a,b,c})=>[a,b,c]));return;}
   let best;
   function at(i){const D=incidence[i].filter(t=>(t.lo&l)===t.lo&&(t.hi&h)===t.hi);if(!best||D.length<best.length)best=D;}
   for(let w=l;w;w&=w-1){at(idx(w&-w));if(!best.length)return;}
   for(let w=h;w;w&=w-1){at(32+idx(w&-w));if(!best.length)return;}
   for(const t of best){current.push(t);cover(l^t.lo,h^t.hi);current.pop();}
 }
 cover(l,h);
 const ms=[];
 for(let a=0;a<9;a++)for(let b=a+1;b<9;b++)for(let c=b+1;c<9;c++)if(new Set([...old[a],...old[b],...old[c]]).size===6)ms.push([a,b,c]);
 const dis=ms.map(A=>ms.map((B,j)=>[B,j]).filter(([B])=>!B.some(q=>A.includes(q))).map(([,j])=>j));
 return {old,ms,dis,packs};
}
const patterns=Object.fromEntries(Object.keys(shapes).map(s=>[s,pattern(s)]));
assert.deepEqual(['9','3+6','3+3+3','4+5'].map(s=>patterns[s].packs.length),[2,6,12,0]);
function permute(arr,act){
 if(!arr.length){act([]);return;}
 for(let i=0;i<arr.length;i++)permute(arr.filter((_,j)=>i!==j),a=>act([arr[i],...a]));
}
const permutations={'9':[],'3+6':[],'3+3+3':[]};
function cyclesOf(V,act){permute(V.slice(1),a=>{if(a[0]<a.at(-1))act([V[0],...a]);});}
cyclesOf(L[9],a=>permutations['9'].push(a));
function subsets(V,k,act,start=0,W=[]){if(!k){act(W.slice());return;}for(let i=start;i<=V.length-k;i++){W.push(V[i]);subsets(V,k-1,act,i+1,W);W.pop();}}
subsets(L[9],3,a=>{const w=L[9].filter(v=>!a.includes(v));cyclesOf(w,b=>permutations['3+6'].push([...a,...b]));});
subsets(L[9].slice(1),2,a=>{const w=L[9].filter(v=>v!==0&&!a.includes(v));subsets(w.slice(1),2,b=>permutations['3+3+3'].push([0,...a,w[0],...b,...w.filter(v=>v!==w[0]&&!b.includes(v))]));});
assert.deepEqual(['9','3+6','3+3+3'].map(s=>permutations[s].length),[20160,5040,280]);
function out(row,mx,my,xy,a,b){
 if(a===9&&b===10)return xy;
 if(a===10&&b===9)return xy^1;
 if(a===9)return (mx>>b)&1;
 if(a===10)return (my>>b)&1;
 if(b===9)return 1-((mx>>a)&1);
 if(b===10)return 1-((my>>a)&1);
 return (row[a]>>b)&1;
}
function check11(row,mx,my,xy,tri,V,shape){
 const keys=new Set(), old=new Set();
 const key=(a,b)=>11*Math.min(a,b)+Math.max(a,b);
 let ct9=0,ct10=0,ctO=0;
 for(const T of tri){
   const [a,b,c]=T, u=out(row,mx,my,xy,a,b),v=out(row,mx,my,xy,b,c),w=out(row,mx,my,xy,c,a);
   assert.ok(u!==v||v!==w);
   ct9+=T.includes(9);ct10+=T.includes(10);ctO+=T.every(q=>q<9);
   for(const [r,s] of [[a,b],[a,c],[b,c]]){
     const z=key(r,s);assert.ok(!keys.has(z));keys.add(z);if(r<9&&s<9&&T.every(q=>q<9))old.add(z);
   }
 }
 assert.equal(tri.length,15);assert.equal(keys.size,45);assert.ok(!keys.has(key(9,10)));
 assert.deepEqual([ctO,ct9,ct10],[9,3,3]);
 const left=new Set();
 for(let a=0;a<9;a++)for(let b=a+1;b<9;b++)if(!old.has(key(a,b)))left.add(key(a,b));
 assert.deepEqual(left,new Set(patterns[shape].old.map(([a,b])=>key(V[a],V[b]))));
}
function scan(shape,row,pairs){
 const {old,ms,dis,packs}=patterns[shape];let examined=0,matchable=0,valid=0,verified=0,example=null;
 const pending=pairs.slice();
 for(const V of permutations[shape]){
   examined++;
   const E9=old.map(([a,b])=>[V[a],V[b]]);let useful=[];
   for(let i=0;i<pending.length;i++){
      const [a,b]=pending[i];
      function matchGood(q){
        const good=E9.map(([s,t])=>{const u=out(row,q,q,0,9,s),v=out(row,q,q,0,s,t),w=out(row,q,q,0,t,9);return u!==v||v!==w;});
        return ms.map(I=>I.every(j=>good[j]));
      }
      const ga=matchGood(a),gb=a===b?ga:matchGood(b);
      let found=false;
      for(let j=0;j<ms.length&&!found;j++)if(ga[j])for(const k of dis[j])if(gb[k]){useful.push([i,j,k]);found=true;break;}
   }
   if(!useful.length)continue;
   matchable++;
   let usable;
   for(const T of packs){
      const T0=T.map(U=>U.map(a=>V[a]));
      let z=true;
      for(const [a,b,c] of T0){
          const u=(row[a]>>b)&1,v=(row[b]>>c)&1,w=(row[c]>>a)&1;
          if(u===v&&v===w){z=false;break;}
      }
      if(z){usable=T0;break;}
   }
   if(!usable)continue;
   valid++;
   for(let Z=useful.length-1;Z>=0;Z--){
      const [i,j,k]=useful[Z],[a,b]=pending[i],full=usable.concat(ms[j].map(s=>[...E9[s],9]),ms[k].map(s=>[...E9[s],10]));
      check11(row,a,b,0,full,V,shape);check11(row,a,b,1,full,V,shape);
      if(!example)example={a,b,V,full};
      verified++;pending.splice(i,1);
   }
   if(!pending.length)break;
 }
 return {examined,matchable,valid,verified,example,pending};
}

function checkPivot(row,mx,my,xy,triples){
 const key=(a,b)=>11*Math.min(a,b)+Math.max(a,b), S=new Set(),ct={old:0,both:0,one:0},adj=[0,0];
 for(const T of triples){
   const [a,b,c]=T,u=out(row,mx,my,xy,a,b),v=out(row,mx,my,xy,b,c),w=out(row,mx,my,xy,c,a);
   assert.ok(u!==v||v!==w);
   const [x,y]=[T.includes(9),T.includes(10)];adj[0]+=x;adj[1]+=y;
   if(x&&y)ct.both++;else if(x||y)ct.one++;else ct.old++;
   for(const [s,t] of [[a,b],[a,c],[b,c]]){const k=key(s,t);assert.ok(!S.has(k));S.add(k);}
 }
 assert.equal(triples.length,15);assert.equal(S.size,45);
 assert.deepEqual(ct,{old:9,both:1,one:5});
 assert.ok(adj[0]===3&&adj[1]===4||adj[0]===4&&adj[1]===3);
}
const {old,ms,packs}=patterns['9'];
const M2=[];
for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)if(new Set([...old[i],...old[j]]).size===4)M2.push([i,j]);
assert.equal(M2.length,27);
const m3=ms.map(r=>r.reduce((z,j)=>z|1<<j,0)),m2=M2.map(r=>r.reduce((z,j)=>z|1<<j,0));
const g2=Array.from({length:512},(_,g)=>M2.map((I,i)=>[I,i]).filter(([,i])=>(g&m2[i])===m2[i]).map(([,i])=>i));
const g3=Array.from({length:512},(_,g)=>ms.map((I,i)=>[I,i]).filter(([,i])=>(g&m3[i])===m3[i]).map(([,i])=>i));
const support=I=>I.reduce((z,j)=>z|(1<<old[j][0])|(1<<old[j][1]),0);
const sup2=M2.map(support),sup3=ms.map(support);
function scanPivot(code,mx,my){
 const row=decode(9,code);
 let examined=0,valid=0;
 for(const V of permutations['9']){
   examined++;
   let T0;
   for(const T of packs){
     const v=T.map(I=>I.map(j=>V[j]));let ok=true;
     for(const [a,b,c] of v){const x=row[a]>>b&1,y=row[b]>>c&1,z=row[c]>>a&1;if(x===y&&y===z){ok=false;break;}}
     if(ok){T0=v;break;}
   }
   if(!T0)continue;valid++;
   function good(mask){
     let z=0;
     for(let j=0;j<9;j++){
       const [a,b]=old[j].map(i=>V[i]);
       const x=mask>>a&1,y=row[a]>>b&1,u=1-(mask>>b&1);
       if(x!==y||y!==u)z|=1<<j;
     }
     return z;
   }
   const gx=good(mx),gy=good(my);
   const PIV=V.reduce((z,v,j)=>z|((((mx^my)>>v&1)^1)<<j),0);
   for(let swap=0;swap<2;swap++){
     const [h3,h2]=swap?[gy,gx]:[gx,gy];
     for(const j of g3[h3])for(const k of g2[h2]){
       if(m3[j]&m2[k])continue;
       const z=PIV&~(sup3[j]|sup2[k]);
       if(!z)continue;
       const pivot=V[idx(z&-z)], x=swap?10:9, y=swap?9:10;
       const T=T0.concat(ms[j].map(i=>[...old[i].map(j=>V[j]),x]),M2[k].map(i=>[...old[i].map(j=>V[j]),y]),[[9,10,pivot]]);
       checkPivot(row,mx,my,0,T);checkPivot(row,mx,my,1,T);
       return {ok:true,examined,valid,certificate:{mx,my,V,pivot,swap,T}};
     }
   }
 }
 return {ok:false,examined,valid};
}
const records=[];let solved=0,examined=0,valid=0,unresolved=[];
for(const {code,twin,pairs} of CASES){
 const rec=[];
 for(const [a,b] of pairs){
   const t=scanPivot(code,a,b);solved+=t.ok;examined+=t.examined;valid+=t.valid;
   if(!t.ok)unresolved.push([code,a,b]);rec.push(t);
 }
 records.push({code,twin,solved:rec.filter(o=>o.ok).length,largest:Math.max(...rec.map(o=>o.examined)),certificates:rec.map(r=>r.certificate??null)});
}
for(const row of records)console.log(JSON.stringify(row));
console.log(JSON.stringify({solved,unresolved,examined,valid,bases:records.length,bothDirections:2*solved}));
