#!/usr/bin/env node
'use strict';
const assert=require('node:assert/strict');
const p=11,N=1<<p,full=N-1, I=Array.from({length:p},(_,i)=>i),pc=b=>31-Math.clz32(b);
const pop=Uint8Array.from({length:N},(_,m)=>m.toString(2).replaceAll('0','').length);

function setOrbit(k){
 const S=new Set();
 for(let m=0;m<N;m++)if(pop[m]===k){
  let q=N;
  for(let a=1;a<p;a++)for(let b=0;b<p;b++){
   let x=0;for(const r of I)if(m>>r&1)x|=1<<((a*r+b)%p);
   q=Math.min(q,x);
  }S.add(q);
 }
 return [...S].sort((a,b)=>a-b).map(q=>I.filter(r=>q>>r&1)); 
}
function minTrans(m){
 let lo=N;
 for(let t=0;t<p;t++){let q=0;for(const i of I)if(m>>i&1)q|=1<<((i+t)%p);lo=Math.min(lo,q);}
 return lo;
}
function options(A,i,limit){
 const a=A[i], allowed=A.map(r=>(r-a+11)%11), byDelta=new Map(allowed.map((d,j)=>[d,j]));
 const Cy=[], paths=[], q=A.length;
 for(let start=0;start<p;start++){
   const V=[start];
   function walk(U){
     const t=V.at(-1), closing=byDelta.get((start-t+11)%11);
     if(V.length>=2&&closing!==undefined){
       const P=V.map((x,j)=>[x,byDelta.get((V[(j+1)%V.length]-x+11)%11)]);
       assert.ok(P.every(v=>v[1]!==i));
       Cy.push([U,P]);
     }
     if(V.length===limit)return;
     for(const d of allowed)if(d){
       const u=(t+d)%11;if(u<=start||U>>u&1)continue;
       V.push(u);walk(U|(1<<u));V.pop();
     }
   }
   walk(1<<start);
 }
 Cy.sort((a,b)=>pop[a[0]]-pop[b[0]]);
 const info=new Map();
 function combine(t,mask,opts){
   if(mask){
    const arr=new Uint8Array(p).fill(1<<i);
    for(const [c,j] of opts)arr[c]=1<<j;
    const S=opts.reduce((s,[c,j])=>s|(1<<((a+c)%11)),0);
    const v={mask,arr,P:opts.slice(),S,w:pop[mask]};paths.push(v);
    for(let m=mask;;m=(m-1)&mask){if(!info.has(m))info.set(m,[]);info.get(m).push(v);if(!m)break;}
   }
   for(let j=t;j<Cy.length;j++){
    const [U,v]=Cy[j];if(pop[mask]+pop[U]>limit)break;if(mask&U)continue;
    const w=opts.concat(v);combine(j+1,mask|U,w);
   }
 }
 combine(0,0,[]);
 for(const v of info.values())v.sort((a,b)=>a.w-b.w);
 return {paths,info};
}
function test(A,target,colTargets,symTargets,minDeg){
 const q=A.length,max=Math.min(colTargets,target-minDeg*(q-1)),opts=A.map((_,i)=>options(A,i,max));
 const used=new Uint8Array(p),co=new Uint8Array(p),so=new Uint8Array(p),V=new Array(q), B=new Set();
 const witnesses=[],freq={},desc={},orbit=[];
 let nodes=0,choices=0,checks=0,tries=0;
 
 function check(){
   checks++;
   const G=I.map(r=>Uint8Array.from(I.map(c=>(r+c)%11)));
   for(let i=0;i<q;i++)for(const [c,j] of V[i].P)G[A[i]][c]=(A[j]+c)%11;
   let dist=0,mR=0,mC=0,mS=0;
   for(const r of I){
     assert.equal(G[r].reduce((m,s)=>m|(1<<s),0),full);
     assert.equal(I.reduce((m,i)=>m|(1<<G[i][r]),0),full);
     for(const c of I)if(G[r][c]!==((r+c)%11)){dist++;mR|=1<<r;mC|=1<<c;mS|=1<<((r+c)%11);}
   }
   assert.equal(dist,target);assert.equal(pop[mR],q);assert.equal(pop[mC],colTargets);assert.equal(pop[mS],symTargets);
   const key=G.map(t=>Array.from(t).join(',')).join(';');
   if(B.has(key))return;B.add(key);
   const W=new Uint8Array(p);
   function dfs(r,U,V){
     if(r===p)return true;
     let T=full^U;while(T){const b=T&-T,c=pc(b),s=1<<G[r][c];T^=b;if(V&s)continue;
       W[r]=c;if(dfs(r+1,U|b,V|s))return true;}
     return false;
   }
   assert.ok(dfs(0,0,0),key);
   const idx=V.map(v=>v.w).sort((a,b)=>a-b).join('');
   freq[idx]=(freq[idx]||0)+1;
   if(witnesses.length<2)witnesses.push([G.map(r=>Array.from(r)),Array.from(W)]);
 }
 function move(i,v,remaining,c,s,w,anchor){
   V[i]=v;
   for(let j=0;j<p;j++)used[j]|=v.arr[j];
   let C=v.mask,S=v.S;
   while(C){const z=C&-C,c=pc(z);C^=z;co[c]++;}
   while(S){const z=S&-S,s=pc(z);S^=z;so[s]++;}
   node(remaining^(1<<i),c|v.mask,s|v.S,w+v.w,anchor);
   for(let j=0;j<p;j++)used[j]^=v.arr[j];
   C=v.mask;S=v.S;
   while(C){const z=C&-C,c=pc(z);C^=z;co[c]--;}
   while(S){const z=S&-S,s=pc(z);S^=z;so[s]--;}
 }
 function node(remaining,c,s,w,anchor){
   nodes++;
   const left=target-w, nc=pop[c],ns=pop[s],nr=pop[remaining];
   if(left<minDeg*nr||left>max*nr||nc>colTargets||ns>symTargets)return;
   let ac=0,as=0;for(let j=0;j<p;j++){ac+=co[j]===1;as+=so[j]===1;}
   if(left<ac+2*(colTargets-nc)||left<as+2*(symTargets-ns))return;
   if(!remaining){check();return;}
   const rr=new Uint16Array(q);
   for(let j=0;j<p;j++){let T=used[j]&remaining;while(T){const b=T&-T,i=pc(b);T^=b;rr[i]|=1<<j;}}
   let T=remaining,best=-1,Mx=1e9,bestOpts=null;
   while(T){
     const b=T&-T,i=pc(b),r=rr[i];T^=b;
     const D=opts[i].info.get(r);if(!D)return;
     const hi=left-minDeg*(nr-1);
     let V=[];
     for(const u of D){
       if(u.w>hi)break;
       if(u.w<minDeg||(i<anchor&&u.w===minDeg))continue;
       if(pop[c|u.mask]>colTargets||pop[s|u.S]>symTargets)continue;
       let ok=true;for(let j=0;j<p;j++)if(used[j]&u.arr[j]){ok=false;break;}
       if(ok)V.push(u);
       if(V.length>=Mx)break;
     }
     if(V.length===0)return;
     if(V.length<Mx){best=i;Mx=V.length;bestOpts=V;}
   }
   for(const v of bestOpts){choices++;move(best,v,remaining,c,s,w,anchor);}
 }
 for(let a=0;a<q;a++)for(const v of opts[a].info.get(1)||[]){
   if(v.w>minDeg)break;
   if(v.w!==minDeg||v.mask!==minTrans(v.mask))continue;
   tries++;
   move(a,v,(1<<q)-1,0,0,0,a);
 }
 return {A,target,colTargets,symTargets,minDeg,nodes,choices,checks,num:B.size,opts:opts.map(x=>x.paths.length),tries,freq,witnesses};
}

const target=Number(process.argv[2]??16), want=Number(process.argv[3]??-1);
for(let r=6;r<=Math.floor((target+2)/3);r++)for(let c=r;c<=Math.min(Math.floor(target/2),Math.floor((target+2-r)/2));c++)
 for(let s=c;s<=Math.min(Math.floor(target/2),target+2-r-c);s++){
  const reps=setOrbit(r);
  assert.equal(reps.length,r===6?6:4);
  let nodes=0,cnt=0,cc=0, freqs={}, first=null;
  const facets=[];
  for(const [idx,A] of reps.entries()){
    if(want>=0&&idx!==want)continue;
    for(let m=2;m<=Math.floor(target/r);m++){
      const z=test(A,target,c,s,m);
      nodes+=z.nodes;cnt+=z.num;cc+=z.checks;
      for(const [i,v] of Object.entries(z.freq))freqs[i]=(freqs[i]||0)+v;
      if(!first&&z.witnesses.length)first=z.witnesses[0];
      facets.push([idx,A,m,z.nodes,z.tries,z.num]);
    }
  }
  console.log(JSON.stringify({tuple:[r,c,s],target,nodes,cnt,cc,freqs,facets,first}));
 }
