#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const n=11, N=1<<n,full=N-1,R=Array.from({length:n},(_,i)=>i),pc=b=>31-Math.clz32(b);
const p=Uint8Array.from({length:N},(_,m)=>m.toString(2).replaceAll('0','').length);
function norm(m,mult,trans){
 let q=N;
 for(const a of mult)for(const b of trans){let t=0;for(const r of R)if(m>>r&1)t|=1<<((a*r+b)%n);q=Math.min(q,t);}
 return q;
}
function repr(k,mult,trans) {
 return [...new Set(Array.from({length:N},(_,m)=>m).filter(m=>p[m]===k).map(m=>norm(m,mult,trans)))];
}
function inspect(A,B,S) {
 const board=R.map(r=>Uint8Array.from(R.map(c=>(r+c)%n)));
 const row=new Uint16Array(n),col=new Uint16Array(n);
 const coords=[];
 for(const r of R)for(const c of R){
   const z=board[r][c];
   if(A>>r&1||B>>c&1||S>>z&1){row[r]|=1<<z;col[c]|=1<<z;coords.push([r,c]);}
 }
 const cons=Array.from({length:3*n*n},()=>[]), opts=[];
 for(const [r,c] of coords){
   let x=row[r]&col[c];
   while(x){const b=x&-x,z=pc(b);x^=b;
     const h=[r*n+c,n*n+r*n+z,2*n*n+c*n+z],t=opts.length;
     opts.push([r,c,z,h]);h.forEach(i=>cons[i].push(t));}
 }
 const ids=R.flatMap(r=>R.flatMap(c=>[r*n+c,n*n+r*n+c,2*n*n+r*n+c])).filter(i=>cons[i].length);
 assert.equal(ids.length,3*coords.length);
 const taken=new Uint8Array(3*n*n);
 let nodes=0,total=0,nonaffine=0,trans=0, maxModified=0,noAffineExample=null;
 const agree=(a,b)=>R.map(r=>(a*r+b)%n);
 const affine=R.slice(1,10).flatMap(a=>R.map(b=>agree(a,b)));
 function witness(){
  let seq=null;for(const q of affine){
   let V=0;for(const r of R)V|=1<<board[r][q[r]];
   if(V===full){seq=q;break;}
  }
  if(!seq){
    nonaffine++;let out=new Int8Array(n).fill(-1);
    function tr(r,U,V){
      trans++;
      if(r===n)return true;let C=full^U;while(C){const b=C&-C,c=pc(b),z=1<<board[r][c];C^=b;if(V&z)continue;out[r]=c;if(tr(r+1,U|b,V|z))return true;}return false;
    }
    assert.ok(tr(0,0,0),JSON.stringify({A,B,S,rows:board.map(x=>Array.from(x))}));
    seq=Array.from(out);
    if(!noAffineExample)noAffineExample=[board.map(r=>Array.from(r)),seq];
  }
  let U=0,V=0,k=0;for(const r of R){const c=seq[r],z=board[r][c];assert.ok(c>=0&&!(U>>c&1)&&!(V>>z&1));U|=1<<c;V|=1<<z;
    for(const s of R)k+=board[r][s]!==((r+s)%n);
  }
  maxModified=Math.max(maxModified,k);
  assert.equal(U,full);assert.equal(V,full);
 }
 function scan(t){
  nodes++;
  if(t===coords.length){total++;witness();return;}
  let best=null;
  for(const i of ids)if(!taken[i]){
    const L=cons[i].filter(j=>opts[j][3].every(q=>!taken[q]));
    if(!L.length)return;
    if(best===null||L.length<best.length){best=L;if(best.length===1)break;}
  }
  assert.ok(best);
  for(const j of best){const [r,c,z,P]=opts[j];board[r][c]=z;P.forEach(i=>taken[i]=1);scan(t+1);P.forEach(i=>taken[i]=0);}
 }
 scan(0);
 assert.ok(total>=1);
 return {nodes,total,nonaffine,trans,maxModified,noAffineExample};
}
const triples=[
 ["2+1+2",repr(2,[1],[0]).map(m=>[3,1,m])],
 ["1+1+3",repr(3,R.slice(1),[0]).map(m=>[1,1,m])],
 ["3+2",repr(3,[1],R).map(m=>[m,3,0])],
 ["3+1+1",repr(3,R.slice(1),[0]).map(m=>[m,1,1])],
 ["2+2+1",repr(2,[1],[0]).map(m=>[3,m,1])],
 ["2+2",repr(2,[1],R).map(m=>[m,3,0])],
 ["2+1+1",[[3,1,1],...R.slice(1).map(i=>[3,1,1<<i])]]
];
for(const [family,C] of triples){
 if(process.argv[2]&&family!==process.argv[2])continue;
 let total=0,nonaffine=0,trans=0,nodes=0,mm=0,ex=null,histo={};
 for(const [A,B,S] of C){const q=inspect(A,B,S);total+=q.total;nonaffine+=q.nonaffine;trans+=q.trans;nodes+=q.nodes;mm=Math.max(mm,q.maxModified);
   if(q.noAffineExample&&!ex)ex={A,B,S,witness:q.noAffineExample};
   histo[q.total]=(histo[q.total]||0)+1;
 }
 console.log(JSON.stringify({family,patterns:C.length,total,nonaffine,trans,nodes,maxModified:mm,histo,ex}));
}
