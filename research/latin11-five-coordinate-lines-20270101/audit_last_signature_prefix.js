#!/usr/bin/env node
'use strict';
// Fixed-row-and-column-mask audit of the cyclic order-eleven Hamming shell.
const ok=require('node:assert/strict'), p=11,L=[...Array(p).keys()],F=2047;
const bit=b=>31-Math.clz32(b), pop=Uint8Array.from({length:F+1},(_,m)=>m.toString(2).split('1').length-1);
const rot=(q,d)=>((q<<d)|(q>>(p-d)))&F;
const arr=m=>L.filter(c=>(m>>c)&1);
function masks(k,reps){
 const out=[];
 for(let mask=1;mask<=F;mask++)if(pop[mask]===k){
   let good=true;
   const origin=arr(mask);
   for(let a=1;a<=(reps?10:1)&&good;a++){
     let m=0;for(const c of origin)m|=1<<((a*c)%p);
     for(let b=0;b<p;b++)if(rot(m,b)<mask){good=false;break}
   }
   if(good)out.push(origin);
 }
 return out;
}
function row(A,B,i,limit,maxExtra){
 const r=A[i],q=B.length,all=(1<<q)-1,
   v=new Uint8Array(q), w=new Uint8Array(q), go=new Uint8Array(q), out=[], cache=new Map();
 const reach=B.map(c=>A.map((a,j)=>[((a+c-r+p)%p),j]).map(([d,j])=>[B.indexOf(d),j]).filter(([k])=>k>=0));
 const reachBits=reach.map(z=>z.reduce((m,[k])=>m|(1<<k),0));
 const dest=Array.from({length:q},(_,j)=>Int8Array.from(B,d=>A.indexOf((d+r-B[j]+p)%p)));
 function perm(Q,D,weight,cm,sm){
   if(weight>limit||weight+pop[Q]<2)return;
   if(!Q){let z=cm,cc=0;while(z){const h=bit(z&-z);let j=h;do{z^=1<<j;j=go[j]}while(j!==h);cc++}if(cc-1>maxExtra)return;out.push([cm,sm,weight,v.slice(),w.slice(),cc-1]);return}
   let pos=-1,want=0,n=q+1;
   for(let left=Q;left;left&=left-1){
    const j=bit(left&-left), u=D&reachBits[j], a=pop[u];
    if(!a)return;
    if(a<n){pos=j;n=a;want=u;if(a===1)break}
   }
   const h=1<<pos, t=1<<((r+B[pos])%p);
   for(let T=want;T;T&=T-1){
    const b=T&-T,k=bit(b);v[pos]=1<<dest[pos][k];w[pos]=(r+B[k])%p;go[pos]=k;
    perm(Q^h,D^b,weight+(pos!==k),cm|(pos===k?0:h),sm|(pos===k?0:t));
   }
 }
 perm(all,all,0,0,0);
 out.sort((a,b)=>a[2]-b[2]);
 return {out,find:(m,b)=>{const i=m|(b<<q);if(!i)return out;if(!cache.has(i))cache.set(i,out.filter(x=>(x[0]&m)===m&&!(x[0]&b)));return cache.get(i)}};
}
const ALL=[];
{
 const w=new Uint8Array(11), syms=L.map(r=>L.map(c=>1<<((r+c)%p)));
 function go(r,U,V){
   if(r===p){ALL.push(w.slice());return;}
   for(let T=F^U;T;T&=T-1){
     const b=T&-T,c=bit(b),s=syms[r][c];if(V&s)continue;
     w[r]=c;go(r+1,U|b,V|s);
   }
 }
 go(0,0,0);
 let seed=154483;
 for(let i=ALL.length-1;i>=1;i--){
   seed=(Math.imul(seed,1664525)+1013904223)>>>0;
   const j=seed%(i+1);[ALL[i],ALL[j]]=[ALL[j],ALL[i]];
 }
}
function audit(A,B,dist,sLo,sHi,fast){
 const k=A.length,l=B.length, colFull=(1<<l)-1,RMax=Math.min(l,dist-2*(k-1)),opts=A.map((_,i)=>row(A,B,i,RMax,dist+2-k-l-sLo));
 const colP=new Uint8Array(l), colM=new Uint8Array(l), smc=new Uint8Array(p), chosen=new Array(k), pool={};
 let nodes=0,leaves=0,affine=0,manual=0,first=null,cycCuts=0,lineCuts=0,disconnected=0;
 const cg=Array.from({length:l},()=>new Int8Array(k).fill(-1)), sg=Array.from({length:p},()=>new Int8Array(k).fill(-1));
 const ce=new Uint8Array(l), cc=new Uint8Array(l), ct=new Uint8Array(l), se=new Uint8Array(p), sc=new Uint8Array(p), st=new Uint8Array(p);
 const ABS=Uint16Array.from({length:1<<l},(_,m)=>B.reduce((z,c,j)=>z|((m>>j&1)?1<<c:0),0));
 const inter=A.map(a=>L.slice(1,10).map(d=>(11-(d*a)%p)%p));
 const exceptions=[];
 const CATALOG=fast?new Array(1<<k):null, PREFERRED=fast?new Array(1<<k):null;
 const D=fast?Array.from({length:k},(_,i)=>Array.from({length:1<<l},(_,mask)=>{const z=[0,0,0];for(let t=mask;t;t&=t-1){const j=i*l+bit(t&-t);z[j>>5]|=1<<(j&31)}return z})):null;
 let prefixCuts=0, templateCount=0;
 if(fast){
   const P=Int8Array.from(L,c=>B.indexOf(c)), full=(1<<k)-1;
   const seen=Array.from({length:1<<k},()=>new Set());
   for(const w of ALL){
      let R=0;const z=[0,0,0];
      for(let i=0;i<k;i++){
         const c=P[w[A[i]]];if(c<0)continue;
         R|=1<<i;const j=i*l+c;z[j>>5]|=1<<(j&31);
      }
      const t=full^R, key=z.join(',');
      for(let q=t;;q=(q-1)&t){
         if(!CATALOG[q])CATALOG[q]=[];
         const set=seen[q];
         if(CATALOG[q].length<160&&!set.has(key)){set.add(key);CATALOG[q].push(z);templateCount++;}
         if(!q)break;
      }
   }
 }
 function stopped(Q, M){
   const f=z=>!((z[0]&M[0])|(z[1]&M[1])|(z[2]&M[2]));
   const z=PREFERRED[Q];if(z&&f(z))return true;
   for(const w of CATALOG[Q]||[])if(f(w)){PREFERRED[Q]=w;return true;}
   return false;
 }
 // In a partial injection, a newly closed directed cycle is necessarily disjoint from the other cycles.
 function add(g,i,j){let u=j,n=1;while(u!==i&&g[u]!==-1){u=g[u];n++}g[i]=j;return u===i?n:0;}
 function excess(e,c,t){let z=0;for(let i=0;i<e.length;i++)z+=Math.max(0,c[i]+(e[i]>t[i])-1);return z;}
 const G=L.map(r=>Uint8Array.from(L,c=>(r+c)%p)), W=new Uint8Array(p), G0=G.map(r=>r.slice());
 function finish(SM){
   let d=0,C=0,S=0;
   const sm=pop[SM];
   for(const [i,r] of A.entries())for(const [j,c] of B.entries()){
     const n=chosen[i][4][j];G[r][c]=n;
     if(n!==G0[r][c]){d++;C|=1<<c;S|=1<<G0[r][c]}
   }
   ok.equal(d,dist);ok.equal(pop[C],l);ok.equal(S,SM);
   for(const r of L){let a=0,b=0;for(const c of L){a|=1<<G[r][c];b|=1<<G[c][r]}ok.equal(a,F);ok.equal(b,F)}
   let todo=[[0,bit(chosen[0][0]&-chosen[0][0])]], trail=new Uint16Array(k), visited=0;
   while(todo.length){const [i,j]=todo.pop(),b=1<<j;if(trail[i]&b)continue;trail[i]|=b;visited++;
     const next=B.indexOf((chosen[i][4][j]-A[i]+p)%p), cell=bit(chosen[i][3][j]);
     ok.ok(next>=0);todo.push([i,next],[cell,j]);
   }
   if(visited!==dist){disconnected++;return;}
   leaves++;
   let good=false;
   for(let d=1;d<=9;d++){
     let blocked=0;
     for(const [i,r] of A.entries())for(let t=chosen[i][0];t;t&=t-1){
       const c=B[bit(t&-t)];blocked|=1<<((c-d*r+11*p)%p);
     }
     if(blocked===F)continue;
     const b=bit((F^blocked)&-(F^blocked));
     for(const r of L){W[r]=(b+d*r)%p;ok.equal(G[r][W[r]],G0[r][W[r]])}
     good=true;break;
   }
   if(good)affine++;
   else{
     manual++;
     function seek(c,U,V){
       if(c===p)return true;
       for(let Q=U;Q;Q&=Q-1){
         const b=Q&-Q,r=bit(b),s=1<<G[r][c];
         if(!(V&s))continue;
         W[r]=c;if(seek(c+1,U^b,V^s))return true;
       }
       return false;
     }
     ok.ok(seek(0,F,F),JSON.stringify(G.map(a=>Array.from(a))));
     exceptions.push([A.flatMap(r=>B.filter(c=>G[r][c]!==G0[r][c]).map(c=>[r,c,G[r][c]])),Array.from(W)]);
   }
   let U=0,V=0;
   for(const r of L){U|=1<<W[r];V|=1<<G[r][W[r]]}ok.equal(U,F);ok.equal(V,F);
   if(!first)first=[G.map(r=>Array.from(r)),Array.from(W)];
   if(!pool[sm])pool[sm]={n:0,af:0,fr:{}};
   const t=pool[sm];t.n++;t.af+=good;
   const z=chosen.map(v=>v[2]).sort((a,b)=>a-b).join('');t.fr[z]=(t.fr[z]||0)+1;
 }
 function node(Q,volume,CM,SM,CY,INT,M,anchor){
   nodes++;
   const pc=pop[CM],ps=pop[SM],nr=pop[Q],left=dist-volume,
     gap=dist+2-k-l-Math.max(sLo,ps)-CY-excess(ce,cc,ct)-excess(se,sc,st);
   if(gap<0){cycCuts++;return}
   const minQ=q=>2*pop[q]+pop[q&((1<<anchor)-1)];
   if(left<minQ(Q)||left>RMax*nr||ps>sHi)return;
   let c1=0,s1=0;
   for(const m of colM)c1+=m===1;
   for(const m of smc)s1+=m===1;
   if(left<2*(l-pc)+c1||left<2*Math.max(0,sLo-ps)+s1)return;
   if(fast&&INT.some(x=>11-pop[x]>left)){lineCuts++;return}
   if(fast&&stopped(Q,M)){prefixCuts++;return}
   if(!Q){if(volume===dist&&CM===colFull&&ps>=sLo)finish(SM);return}
   const forced=new Uint16Array(k);
   for(const c of B.keys())for(let T=colP[c]&Q;T;T&=T-1)forced[bit(T&-T)]|=1<<c;
   let best=null,j=-1,CBlocked=0,SBlocked=0;
   if(!gap){
      for(let c=0;c<l;c++)if(cc[c]&&ce[c]===ct[c])CBlocked|=1<<c;
      for(let s=0;s<p;s++)if(sc[s]&&se[s]===st[s])SBlocked|=1<<s;
   }
   for(let T=Q;T;T&=T-1){
     const i=bit(T&-T), cand=[],hi=left-minQ(Q^(1<<i));
     let blocked=CBlocked; if(SBlocked)for(let j=0;j<l;j++)if(SBlocked&(1<<((A[i]+B[j])%p)))blocked|=1<<j;
     if(forced[i]&blocked)return;
     for(const v of opts[i].find(forced[i],blocked)){
       if(v[2]>hi)break;
       if(v[2]<2+(i<anchor))continue;
       const ns=pop[SM|v[1]];
       if(ns>sHi || v[5]+Math.max(0,ns-Math.max(sLo,ps))>gap)continue;
       let good=true;for(let c=0;c<l;c++)if(colP[c]&v[3][c]){good=false;break}
       if(good)cand.push(v);
       if(best&&cand.length>=best.length)break;
     }
     if(!cand.length)return;
     if(!best||cand.length<best.length){best=cand;j=i;if(cand.length===1)break}
   }
   for(const v of best)move(j,v,Q,volume,CM,SM,CY,INT,M,anchor);
 }
 function move(j,v,Q,volume,CM,SM,CY,INT,M,anchor){
     chosen[j]=v;
     for(let c=0;c<l;c++){colP[c]|=v[3][c];colM[c]+=(v[0]>>c)&1}
     for(let T=v[1];T;T&=T-1)smc[bit(T&-T)]++;
     const delta=[];
     for(let T=v[0];T;T&=T-1){
       const c=bit(T&-T), h=bit(v[3][c]), s=v[4][c];
       const u=add(cg[c],j,h),w=add(sg[s],h,j);
       ce[c]++;cc[c]+=(u>0);ct[c]+=u;
       se[s]++;sc[s]+=(w>0);st[s]+=w;
       delta.push([c,h,s,u,w]);
     }
     const X=fast?D[j][v[0]]:M;
     node(Q^(1<<j),volume+v[2],CM|v[0],SM|v[1],CY+v[5],fast?INT.map((x,d)=>x|rot(ABS[v[0]],inter[j][d])):INT,fast?[M[0]|X[0],M[1]|X[1],M[2]|X[2]]:M,anchor);
     for(let c=0;c<l;c++){colP[c]^=v[3][c];colM[c]-=(v[0]>>c)&1}
     for(let T=v[1];T;T&=T-1)smc[bit(T&-T)]--;
     for(const [c,h,s,u,w] of delta){cg[c][j]=sg[s][h]=-1;ce[c]--;cc[c]-=(u>0);ct[c]-=u;se[s]--;sc[s]-=(w>0);st[s]-=w}
 }
 for(const i of A.keys())for(const v of opts[i].out){
   if(v[2]>2)break;
   move(i,v,(1<<k)-1,0,0,0,0,new Uint16Array(9),[0,0,0],i);
 }

 ok.equal(affine+manual,leaves);
 return {leaves,affine,manual,pool,nodes,first,cycCuts,lineCuts,disconnected,exceptions,prefixCuts,templateCount};
}


const volume=Number(process.argv[2]??21),r=Number(process.argv[3]??8),c=Number(process.argv[4]??7),ns=Number(process.argv[5]??8),which=process.argv[6]??'';
ok.ok(volume<3*r,'Every board in this invocation must have a degree-two row');
const AR=masks(r,true),AC=masks(c,false);
let n=0,pc=0,cy=0,li=0,di=0,tm=0,unhit=0,axes=[],ex=[];
for(const [i,a] of AR.entries()){
  if(which&&which!==String(i))continue;
  let num=0,npc=0,nt=0,last=[];
  for(const B of AC){
     const A=a.slice().sort((u,v)=>{
       const deg=x=>B.reduce((n,c,j)=>n+B.slice(j+1).filter(d=>a.includes((x+d-c+p)%p)&&a.includes((x+c-d+p)%p)).length,0);
       return deg(u)-deg(v)||u-v;
     });
     const o=audit(A,B,volume,ns,ns,true);n+=o.nodes;pc+=o.prefixCuts;cy+=o.cycCuts;li+=o.lineCuts;di+=o.disconnected;tm+=o.templateCount;
     npc+=o.prefixCuts;nt+=o.nodes;num+=o.leaves;
     ex.push(...o.exceptions);unhit+=o.manual;last.push([B,o.nodes,o.prefixCuts,o.leaves]);
  }
  axes.push(i);console.log(JSON.stringify({axis:i,A:a,nt,npc,num,last}));
}
console.log(JSON.stringify({volume,r,c,ns,axes,additiveAll:ALL.length,n,pc,cy,li,di,tm,unhit,ex}));
