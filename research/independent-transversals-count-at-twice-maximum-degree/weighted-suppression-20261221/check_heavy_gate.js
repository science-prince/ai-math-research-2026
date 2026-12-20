const result=(()=>{

function flow(M,B,C,delta, cL=null,cR=null){
 const q=M.length, u=2*q+2, s=u-2,t=u-1, a=Array.from({length:u},()=>new Int16Array(u)), parent=new Int16Array(u);
 for(let i=0;i<q;i++){a[s][i]=cL?cL[i]:(B[i]===delta?q:delta);a[q+i][t]=cR?cR[i]:(C[i]===delta?q:delta);}
 for(let i=0;i<q;i++)for(let j=0;j<q;j++)if(!M[i][j]&&B[i]+C[j]>=delta)a[i][q+j]=1;
 let f=0;
 for(;;){parent.fill(-1);parent[s]=s; let Q=[s];for(let k=0;k<Q.length&&parent[t]===-1;k++)for(let j=0;j<u;j++)if(a[Q[k]][j]&&parent[j]===-1){parent[j]=Q[k]; Q.push(j);}
 if(parent[t]===-1)break;
 let v=t;for(;v!==s;v=parent[v]){a[parent[v]][v]--;a[v][parent[v]]++}f++;
 } return f;
}

let counters=[],stats={},seed=829167; function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
function par(M,d){
 let q=M.length,R=M.map(x=>x.reduce((s,y)=>s+y,0)), C=R.map((_,j)=>M.reduce((s,x)=>s+x[j],0)), b=R.reduce((s,x)=>s+x,0);
 if(Math.max(...R,...C)>d||b<=d*d)return;
 let bad=null,mval=0;for(let mask=1;mask<(1<<q);mask++){
  let S=[];for(let i=0;i<q;i++)if((mask>>i)&1)S.push(i);
  if(S.length>d||S.some(i=>R[i]===d))continue;
  let N=C.map((c,j)=>Math.max(0,c-S.reduce((s,i)=>s+M[i][j],0)-d+S.length)).reduce((s,x)=>s+x,0);
  if(N>S.length*d){bad=S;mval=N;break;}
 }
 let z=flow(M,R,C,d), ret=stats[d+','+b]??={all:0,flow:0,suppress:0,bothfail:0};ret.all++;
 if(z>=2*d*d)ret.flow++;
 if(!bad)ret.suppress++;
 if(z<2*d*d&&bad){ret.bothfail++;if(counters.length<20)counters.push({d,b,R,C,M,z,bad,mval});}
}
for(let d=1;d<=2;d++){let q=2*d;for(let k=0;k<(1<<(q*q));k++)par(Array.from({length:q},(_,i)=>Array.from({length:q},(_,j)=>(k>>(q*i+j))&1)),d);}
for(let d=3;d<=5;d++){let q=2*d;for(let k=0;k<6000;k++){
 let M=Array.from({length:q},()=>new Array(q).fill(0)), P=[],r=new Int8Array(q),c=new Int8Array(q);
 for(let i=0;i<q;i++)for(let j=0;j<q;j++)P.push([i,j]);for(let i=P.length-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[P[i],P[j]]=[P[j],P[i]]}
 let level=.30+.70*rnd();for(let [i,j] of P)if(r[i]<d&&c[j]<d&&rnd()<level){M[i][j]=1;r[i]++;c[j]++}
 par(M,d);
}}
return {stats,counters}

})();
console.log(JSON.stringify(result,null,2));

