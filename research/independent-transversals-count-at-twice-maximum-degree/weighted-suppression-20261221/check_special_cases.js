const result=(()=>{

function assert(x,m){if(!x)throw Error(m)}
let seed=0x61217113; function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
function shuffle(list){for(let i=list.length-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[list[i],list[j]]=[list[j],list[i]]}return list}
function graph(n,d,Q,p){
 let k=2*d, a=Array.from({length:n*k},()=>new Uint8Array(n*k)), ed=[], deg=new Int8Array(n*k);
 for(const [j,i] of Q)for(let x=0;x<k;x++)for(let y=0;y<k;y++)ed.push([j*k+x,i*k+y]);
 for(const [x,y] of shuffle(ed))if(deg[x]<d&&deg[y]<d&&rnd()<=p){a[x][y]=a[y][x]=1;deg[x]++;deg[y]++}
 return a;
}
function exact(a,n,d){
 let k=2*d, x=new Int8Array(n), C=0; function dfs(i){if(i===n){C++;return;} for(let v=0;v<k;v++){let t=k*i+v, j=0; while(j<i&&!a[t][x[j]])j++;if(j===i){x[i]=t;dfs(i+1)}}}dfs(0);return C;
}
function components(a,n,d){
 let k=2*d, adj=Array.from({length:n},()=>[]);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let z=false;for(let x=0;x<k;x++)for(let y=0;y<k;y++)if(a[k*i+x][k*j+y])z=true;
 if(z){adj[i].push(j);adj[j].push(i);}}
 let seen=new Set, out=[];
 for(let i=0;i<n;i++)if(!seen.has(i)){let cc=[i];seen.add(i);for(let j=0;j<cc.length;j++)for(const v of adj[cc[j]])if(!seen.has(v)){seen.add(v);cc.push(v)}out.push({cc,edges:cc.reduce((s,i)=>s+adj[i].length,0)/2});}
 return {out,adj}
}
function cycle(n){return Array.from({length:n},(_,i)=>[i,(i+1)%n]);}
function cyclic(n,d){
 let k=2*d, a=Array.from({length:n*k},()=>new Uint8Array(n*k));
 for(let i=0;i<n;i++)for(let x=0;x<d;x++)for(let y=d;y<2*d;y++){let u=k*i+x,v=k*((i+1)%n)+y;a[u][v]=a[v][u]=1;}return a;
}
function weights(a,n,d,center){
 let k=2*d, e=0;for(let x=0;x<k;x++)for(let y=0;y<n*k;y++)if(Math.floor(y/k)!==center)e+=a[k*center+x][y];return d**(n-2)*(4*d*d-e);
}
let totals={}, samples={}, wedges=0;
function add(cat, n,d,result){
 let r=totals[cat]??=[0,Infinity,0];r[0]++; r[1]=Math.min(r[1],result/(d**n));r[2]+=Number(result===2*d**n);
 let m=samples[cat]??={};let key=`${n},${d}`;m[key]=(m[key]??0)+1;
}
for(let n=3;n<=8;n++)for(let d=1;d<=3;d++){
 let Q=cycle(n), a=cyclic(n,d);
 let c=exact(a,n,d);assert(c===2*d**n,'tight cyclic'); add('tight-cycle',n,d,c);
 for(let t=0;t<16;t++){
  a=graph(n,d,Q,.28+.7*rnd()); let c=exact(a,n,d), co=components(a,n,d);
  assert(c>=2**co.out.length*d**n,'pseudo comps');
  if(co.out.length===1&&co.out[0].edges===n)for(let i=0;i<n;i++)assert(c>=weights(a,n,d,i),'cycle residual');
  let w=a.some((row,v)=>new Set([...row.keys()].filter(u=>row[u]).map(u=>Math.floor(u/(2*d)))).size>=2);wedges+=Number(w);
  add('random-cycle',n,d,c);
 }
}
for(let n=1;n<=8;n++)for(let d=1;d<=3;d++){
 for(let t=0;t<13;t++){
 let Q=Array.from({length:n-1},(_,j)=>[j+1,Math.floor(rnd()*(j+1))]), a=graph(n,d,Q,.25+.75*rnd()), c=exact(a,n,d), co=components(a,n,d);
 assert(c>=2**co.out.length*d**n,'tree comps');
 if(co.out.length===1&&n>=3)assert(c>2*d**n,'strict tree');
 add('tree',n,d,c);
 }}
for(let n=4;n<=9;n++)for(let d=1;d<=3;d++){
 for(let t=0;t<16;t++){
 let Q=Array.from({length:n-2},(_,j)=>[[0,j+2],[1,j+2]]).flat();
 if(t%2)Q.push([0,1]);
 let a=graph(n,d,Q,.30+.69*rnd()), c=exact(a,n,d);
 assert(c>=((2*d)**n)/8,'two hubs'); add('two-hubs',n,d,c);
 }}
for(let n=5;n<=8;n++)for(let d=1;d<=3;d++){
 for(let t=0;t<16;t++){
 let split=2+Math.floor(rnd()*(n-3));
 let ls=Array.from({length:split},(_,j)=>j+1), rs=Array.from({length:n-split-1},(_,j)=>j+split+1);
 if(rs.length<2)continue;
 let Q=[ls,rs].flatMap(ids=>[[0,ids[0]],...ids.slice(1).map((x,j)=>[ids[j],x]),[ids[ids.length-1],0]]);
 let a=graph(n,d,Q,.4+.59*rnd()), c=exact(a,n,d);
 assert(c>=3*d**n,'two-petal flower'); add('flower',n,d,c);
 }}
return {totals,wedges,samples};

})();
console.log(JSON.stringify(result,null,2));

