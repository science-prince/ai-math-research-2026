'use strict';
const E=(V)=>V.flatMap((u,i)=>V.slice(i+1).map(v=>[u,v]));
const I=n=>Array.from({length:n},(_,i)=>i);
const pc=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
const idx=x=>31-Math.clz32(x);
function pm(S,T,max=false){
 const out=[],q=[];
 function rec(i,R){
   if(i===S.length){if(!max||q.length===Math.min(S.length,T.length))out.push(q.slice());return;}
   if(!max||S.length-i+q.length>Math.min(S.length,T.length))rec(i+1,R);
   for(let w=R;w;w&=w-1){const b=w&-w,k=idx(b);q.push([S[i],T[k]]);rec(i+1,R^b);q.pop();}
 }
 rec(0,(1<<T.length)-1);return out;
}
function check(shape){
 let [A,B]=shape,sz=8, ia=0,ib=4;
 const ca=[-1,-1],cb=[-1,-1],C0=[],C1=[];
 for(let j=0;j<2;j++){
   const V=j?C1:C0;
   if(A>>j&1){ca[j]=ia++;V.push(ca[j]);}
   if(B>>j&1){cb[j]=ib++;V.push(cb[j]);}
   while(V.length<3)V.push(sz++);
 }
 const An=I(4).slice(ia),Bn=I(4).map(i=>i+4).filter(i=>i>=ib),FV=C0.concat(C1).filter(a=>a>=8);
 const extraAB=pm(An,Bn,true);
 function crossed(role){
    const L=pm(C0.filter(x=>x!==role[0]),C1.filter(x=>x!==role[1]));
    return role.every(x=>x>=0)?L.map(P=>P.concat([[role[0],role[1]]])):L;
 }
 const RA=crossed(ca),RB=crossed(cb),G=new Uint16Array(sz);
 function add(P){for(const [a,b] of P){G[a]|=1<<b;G[b]|=1<<a;}}
 function hasK5(){
   function walk(V,d){if(d===5)return true;if(pc(V)<5-d)return false;for(;V;V&=V-1){const b=V&-V;if(walk((V^b)&G[idx(b)],d+1))return true;}return false;}
   return walk((1<<sz)-1,0);
 }
 const color=new Uint8Array(sz);
 let inner=0,none=0,cliques=0,good=0,example=null,nodes=0;
 function solve(R){
    nodes++;if(!R)return true;
    let best=-1,allowed=0,score=0;
    for(let W=R;W;W&=W-1){
      const b=W&-W,v=idx(b);
      let P=15;for(let H=G[v]&~R;H;H&=H-1)P&=~color[idx(H&-H)];
      if(!P)return false;
      const p=(4-pc(P))*16+pc(G[v]&R);
      if(p>score||best<0){score=p;best=v;allowed=P;}
    }
    for(let T=allowed;T;T&=T-1){const c=T&-T;color[best]=c;if(solve(R^(1<<best)))return true;}
    return false;
 }
 for(const X of RA)for(const Y of RB){
   const aBusy=new Set(X.flat()),bBusy=new Set(Y.flat());
   const extA=pm(An,FV.filter(u=>!bBusy.has(u)),true),extB=pm(Bn,FV.filter(u=>!aBusy.has(u)),true);
   for(const ab of extraAB)for(const xa of extA)for(const xb of extB){
     inner++;G.fill(0);add(E([0,1,2,3]));add(E([4,5,6,7]));add(E(C0));add(E(C1));add(X);add(Y);add(ab);add(xa);add(xb);
     for(let i=0;i<4;i++)color[i]=1<<i;
     if(solve(((1<<sz)-1)^15)){for(let i=0;i<sz;i++)for(let W=G[i];W;W&=W-1)if(color[i]===color[idx(W&-W)])throw new Error('improper coloring');good++;continue;}
     if(hasK5()){cliques++;continue;}
     none++;if(!example)example={A,B,sz,C0,C1,X,Y,ab,xa,xb,G:Array.from(G)};
   }
 }
 return {shape,sz,levels:[RA.length,RB.length,extraAB.length],inner,good,cliques,none,example,nodes};
}
const shapes=[[1,1],[1,2],[3,1],[3,3]];
const rows=shapes.map(check);
console.log(JSON.stringify({rows,all:rows.reduce((a,b)=>a+b.inner,0),fails:rows.reduce((a,b)=>a+b.none,0)}));
