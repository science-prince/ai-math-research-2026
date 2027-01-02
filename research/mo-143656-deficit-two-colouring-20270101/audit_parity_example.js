'use strict';
const r0=Array.from({length:9},(_,j)=>{const a=Math.floor(j/3),b=j%3;return [1+a,1+b,1+(a+b)%3]});
const H=[...r0,[3,3,3],[1,0,0],[2,0,0],[0,1,0],[0,2,0],[0,0,1],[0,0,2]];
function ok(x,m){if(!x)throw new Error('assertion: '+m);}
const N=H.length,ALL=(1<<N)-1;
ok(H.length===16,'length');
for(let i=0;i<3;i++)for(let j=0;j<4;j++)ok(H.filter(t=>t[i]===j).length===4,'degree');
ok(H.every(t=>t.filter(x=>x===0).length%2===0),'parity');
const pc=x=>{let z=0;for(;x;x&=x-1)z++;return z;};
const pi=x=>31-Math.clz32(x);
const adj=H.map((t,i)=>H.reduce((z,u,j)=>i!==j&&t.some((v,k)=>v===u[k])?(z|1<<j):z,0));
const allM=[];
function rec(next,used,X){
 if(next===N){allM.push({X,used});return;}
 rec(next+1,used,X);
 const [a,b,c]=H[next];
 if(!(used[0]>>a&1)&&!(used[1]>>b&1)&&!(used[2]>>c&1))rec(next+1,[used[0]|1<<a,used[1]|1<<b,used[2]|1<<c],X|1<<next);
}
rec(0,[0,0,0],0);
ok(Math.max(...allM.map(m=>pc(m.X)))===3,'no perfect matching');
function cluster(S,j=0){if(!S)return j;let best=j;for(let K=S;K;K&=K-1){const b=K&-K,u=pi(b);best=Math.max(best,cluster((S&~(b-1)&~b)&adj[u],j+1));}return best;}
function recolor(S,max){
 const C=Array(H.length).fill(-1);
 function search(S){
   if(!S)return true;
   let p=-1,k=-1,cc=0;
   for(let K=S;K;K&=K-1){const b=K&-K,u=pi(b);let mask=0;for(let w=adj[u];w;w&=w-1){const v=pi(w&-w);if(C[v]>=0)mask|=1<<C[v];}
      const q=pc(mask)*32+pc(adj[u]&S);if(q>k){k=q;p=u;cc=mask;}
   }
   for(let a=0;a<max;a++)if(!(cc>>a&1)){C[p]=a;if(search(S^(1<<p)))return true;C[p]=-1;}
   return false;
 }
 return search(S)?C:null;
}
let pairs=0,lex=0,zmin=999,before={},after={},cliquenums={},num4=0,proof=null,bad=null;
for(const A of allM)for(const B of allM)if(A.X<B.X&&!(A.X&B.X)&&pc(A.X)+pc(B.X)===6){
 let R=ALL^(A.X|B.X),Z=A.used.reduce((s,v,i)=>s+pc(15^(v|B.used[i])),0),W=cluster(R);pairs++;
 if(Z<zmin){lex=0;zmin=Z;after={};}
 if(Z===zmin){lex++;after[W]=(after[W]??0)+1;}
 before[W]=(before[W]??0)+1;
 cliquenums[Z]??={};cliquenums[Z][W]=(cliquenums[Z][W]??0)+1;
 if(W===6&&!bad)bad={A:A.X,B:B.X,Z};
 const c=recolor(R,4);if(c){num4++;if(Z===0&&!proof)proof={A:A.X,B:B.X,Z,c};}
}
ok(pairs>0&&zmin===0&&bad,'example distinguishes criteria');
ok(Object.keys(after).every(k=>Number(k)<=4),'lex-min residual K5-free');
const shapes=[];
for(let p=1;p<=4;p++)for(let q=1;q<=4;q++)for(let t=1;t<=4;t++)for(let r=0;r<=1;r++)if(p+q+t+r>=5&&p+q+r<=4&&p+t+r<=4&&q+t+r<=4)shapes.push({p,q,t,r,n:p+q+t+r,degrees:[p+q+r,p+t+r,q+t+r].sort()});
console.log(JSON.stringify({H,matchingCount:allM.length,pairs,lex,zmin,before,after,num4,cliquenums,proof,bad,cliqueShapes:[...new Set(shapes.map(a=>a.n+':'+a.degrees.join(',')))].sort()}));
