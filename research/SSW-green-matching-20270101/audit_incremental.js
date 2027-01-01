'use strict';
const assert=require('node:assert/strict');
function run(n){
  const A=Array.from({length:n},()=>Array(n).fill(-1));
  let green=0, nodes=0, leaves=0, rainbowReject=0, backwardsReject=0, reachedCandidates=0;
  const R=Array.from({length:3},()=>Array.from({length:n},(_,i)=>1<<i));
  const prev=Array.from({length:n},(_,i)=>(i+n-1)%n);
  const undone=[];
  function place(i,j,c,callback){
    const mask=(1<<i)|(1<<j);
    if(c===2 && (green&mask))return;
    for(let z=0;z<n;z++){
      const a=A[j][z],b=A[z][i];
      if(a>=0&&b>=0&&a!==b&&a!==c&&b!==c){rainbowReject++;return;}
    }
    const row=R[c], mark=undone.length, e=1<<i, out=row[j];
    for(let a=0;a<n;a++) if((row[a]&e)&&((row[a]|out)!==row[a])){
      undone.push(a,row[a]);row[a]|=out;
    }
    let no=false;
    for(let a=0;a<n;a++)if(row[a]&(1<<prev[a])){no=true;break;}
    if(!no){
       A[i][j]=c;if(c===2)green|=mask;
       callback();
       A[i][j]=-1;if(c===2)green^=mask;
    }else backwardsReject++;
    while(undone.length>mark){ const val=undone.pop();row[undone.pop()]=val;}
  }
  const tasks=[];
  for(let i=1;i<=n-2;i++)tasks.push([i,i+1,1]);
  for(let k=2;k<=(n>>1);k++){
    for(let i=0;i<n;i++){
      const j=(i+k)%n;
      if(k*2===n&&i>j)continue;
      tasks.push([i,j,0]);
    }
  }
  assert.equal(tasks.length,(n*(n-1))/2-2);
  const odds=[];
  function dfs(t){
    nodes++;
    if(t===tasks.length){
      leaves++;
      for(let i=0;i<n;i++){
        const current=R[0][i]|R[1][i]|R[2][i];
        if(current!==(((1<<n)-1)^(1<<prev[i])))return;
      }
      // If any R/B path already connects u/v, this is not the anchored case.
      if((R[0][n-1]|R[1][n-1])&1)return;
      reachedCandidates++;
      odds.push(A.map(r=>r.slice()));
      return;
    }
    const [i,j,dir]=tasks[t];
    const next=()=>dfs(t+1);
    for(let c=0;c<3;c++){place(i,j,c,next);if(!dir)place(j,i,c,next);}
  }
  place(n-1,0,2,()=>place(0,1,0,()=>dfs(0)));
  assert.equal(reachedCandidates,0,JSON.stringify(odds));
  console.log(JSON.stringify({n,nodes,leaves,rainbowReject,backwardsReject,reachedCandidates}));
}
const top=Number(process.argv[2]??8);
for(let n=4;n<=top;n++)run(n);
