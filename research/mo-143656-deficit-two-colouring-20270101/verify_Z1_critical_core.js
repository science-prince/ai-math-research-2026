#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const I=n=>Array.from({length:n},(_,j)=>j), idx=x=>31-Math.clz32(x);
function pc(x){x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
const T=[];for(const a of [0,1,2])for(const b of [0,1,2])for(const c of [0,1,2])if(a||b||c)T.push([a,b,c]);
const index=new Map(T.map((s,i)=>[s.join(''),i])),perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const cfg={stats:{},bad:[],shapeNumber:0},limited=Number(process.argv[2]??1000000),minn=Number(process.argv[3]??7),maxn=Number(process.argv[4]??14);
const MC=new Map();

function MC0(n){
 if(MC.has(n))return MC.get(n);
 const U=[],E=[],all=[];
 function pairing(V){
   if(!V){all.push({un:U.length,P:E.slice()});return;}
   const b=V&-V,i=idx(b),W=V^b;
   for(let w=W;w;w&=w-1){const b=w&-w,j=idx(b);E.push([i,j]);pairing(W^b);E.pop();}
 }
 function left(rem,S,start=0){
   if(!rem){pairing(((1<<n)-1)^S);return;}
   for(let a=start;a<=n-rem;a++){U.push(a);left(rem-1,S|1<<a,a+1);U.pop();}
 }
 for(let k=n%2;k<=n;k+=2)left(k,0);
 MC.set(n,all);return all;
}
function verify(V,C){
 const n=V.length;
 const G=new Uint32Array(n), D=new Uint32Array(n);
 function add(a,b){if(D[a]>>b&1)return -1;if(G[a]>>b&1){D[a]|=1<<b;D[b]|=1<<a;return 1;}G[a]|=1<<b;G[b]|=1<<a;return 0;}
 const H=I(6).map(()=>[]), low=I(3).map(()=>[]);
 for(let v=0;v<n;v++)for(let i=0;i<3;i++)if(V[v][i])H[2*i+V[v][i]-1].push(v);else low[i].push(v);
 let Q0=0;
 for(const K of H)for(let i=0;i<K.length;i++)for(let j=i+1;j<K.length;j++){const q=add(K[i],K[j]);if(q<0)return;Q0+=q;}
 const ceiling=5+6*C+16-3*n;
 if(4*Q0>ceiling)return;
 const baseDegree=G.map(pc);
 for(let a=0;a<n;a++)if(baseDegree[a]+V[a].reduce((x,t)=>x+(t===0),0)<4)return;
 low.sort((a,b)=>a.length-b.length);
 const levels=low.map(L=>MC0(L.length).filter(q=>2*q.un<=ceiling-4*Q0).map(q=>({un:q.un,p:q.P.map(([a,b])=>[L[a],L[b]])})));
 const par=I(4).map(()=>0),after=I(4).map(()=>new Uint8Array(n));
 for(let i=2;i>=0;i--){par[i]=par[i+1]+(low[i].length%2);for(let a=0;a<n;a++)after[i][a]=after[i+1][a]+(low[i].includes(a)?1:0);}
 const stat=cfg.stats[n]??={shapes:0,completions:0,k5:0,nonFour:0,nodeSearch:0};stat.shapes++;
 const colour=new Uint8Array(n);
 function f(W){
   stat.nodeSearch++;if(!W)return true;
   let best=-1,score=-1,allow=0;
   for(let R=W;R;R&=R-1){
       const v=idx(R&-R);let m=0;
       for(let J=G[v]&~W;J;J&=J-1)m|=colour[idx(J&-J)];
       if(m===15)return false;
       const s=pc(m)*32+pc(G[v]&W);
       if(s>=score){score=s;best=v;allow=15^m;}
   }
   const U=W^(1<<best);
   for(let R=allow;R;R&=R-1){colour[best]=R&-R;if(f(U))return true;}
   return false;
 }
 const H3=H[0];assert.equal(H3.length,4);
 let rootMask=(1<<n)-1;for(let i=0;i<4;i++){rootMask^=1<<H3[i];}
 function k5(S,d=0){
   if(d===5)return true;if(pc(S)<5-d)return false;
   for(;S;S&=S-1){const b=S&-S;if(k5((S^b)&G[idx(b)],d+1))return true;}
   return false;
 }

 const L=[];
 function rec(j,un,Q){
    if(2*(un+par[j])+4*Q>ceiling)return;
    for(let a=0;a<n;a++)if(pc(G[a])+after[j][a]<4)return;
    if(j===3){
       stat.completions++;
       for(let i=0;i<4;i++)colour[H3[i]]=1<<i;
       if(f(rootMask)){
          for(let a=0;a<n;a++)for(let W=G[a];W;W&=W-1)assert.notEqual(colour[a],colour[idx(W&-W)]);
          return;
       }
       if(k5((1<<n)-1)){stat.k5++;return;}
       stat.nonFour++;cfg.bad.push({n,h:C,heavy:V,low:L.slice(),adj:Array.from(G),double:Q,single:un});return;
    }
    for(const {un:u,p} of levels[j]){
       if(2*(un+u+par[j+1])+4*Q>ceiling)break;
       let z=Q;const ops=[];
       for(const [a,b] of p){
         const q=add(a,b);
         if(q<0){z=-1;break;}
         z+=q;ops.push([a,b,q]);
         if(2*(un+u+par[j+1])+4*z>ceiling){z=-1;break;}
       }
       if(z>=0){L[j]=p;rec(j+1,un+u,z);}
       for(const [a,b,q] of ops){const A=q===0?G:D;A[a]^=1<<b;A[b]^=1<<a;}
       if(cfg.bad.length>=3)return;
    }
 }
 rec(0,0,Q0);
}
function run(hs){
 const h=hs[1]+hs[2],q=[4,0,...hs.slice(1).flatMap(n=>[n>=1?3:0,n>=2?3:0])],vs=[];
 for(const [i,S] of T.entries()){
   if(S.some((v,j)=>v>hs[j]))continue;
   const L=S.map((v,j)=>v===0?-1:2*j+v-1).filter(v=>v>=0);
   vs.push({i,L,n:L.length});
 }
 const order=vs.filter(t=>t.n>1).sort((a,b)=>b.n-a.n||a.i-b.i),one=vs.filter(t=>t.n===1);
 const V=new Uint8Array(26), maps=[];
 for(const P of perms)if(P[0]===0&&P.every((p,j)=>hs[p]===hs[j]))for(let s=0;s<8;s++)if(hs.every((n,j)=>n===2||!(s>>j&1))){
    maps.push(T.map(t=>index.get(P.map((p,j)=>t[p]&&(s>>j&1)?3-t[p]:t[p]).join(''))));
 }
 function canonical(){
   for(const m of maps)for(let i=0;i<V.length;i++){if(V[m[i]]>V[i])return false;if(V[m[i]]<V[i])break;}
   return true;
 }
 function rec(i,reduction){
   if(cfg.shapeNumber>=limited||cfg.bad.length>=3)return;
   if(i===order.length){
      const n=4+3*h-reduction,par=(n-4)%2+hs.slice(1).reduce((z,i)=>z+((n-3*i)%2),0);
      if(n<minn||n>maxn||6*h+21<3*n+2*par)return;
      for(const t of one)V[t.i]=q[t.L[0]];
      if(canonical()){
         cfg.shapeNumber++;
         verify([...V].flatMap((x,i)=>Array(x).fill(T[i])),h);
      }
      return;
   }
   const t=order[i],z=Math.min(...t.L.map(j=>q[j]),t.n===3?1:3);
   for(let X=0;X<=z;X++){
      if(X)for(const j of t.L)q[j]--;
      V[t.i]=X;rec(i+1,reduction+X*(t.n-1));
   }
   for(const j of t.L)q[j]+=z;V[t.i]=0;
 }
 rec(0,0);
}
for(const hs of [[1,2,2],[1,2,1],[1,2,0],[1,1,1],[1,1,0],[1,0,0]])run(hs);
console.log(JSON.stringify(cfg));
