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
function row(A,B,i,limit){
 const r=A[i],q=B.length,all=(1<<q)-1,
   v=new Uint8Array(q), w=new Uint8Array(q), out=[], cache=new Map();
 const reach=B.map(c=>A.map((a,j)=>[((a+c-r+p)%p),j]).map(([d,j])=>[B.indexOf(d),j]).filter(([k])=>k>=0));
 const reachBits=reach.map(z=>z.reduce((m,[k])=>m|(1<<k),0));
 const dest=Array.from({length:q},(_,j)=>Int8Array.from(B,d=>A.indexOf((d+r-B[j]+p)%p)));
 function perm(Q,D,weight,cm,sm){
   if(weight>limit||weight+pop[Q]<2)return;
   if(!Q){out.push([cm,sm,weight,v.slice(),w.slice()]);return}
   let pos=-1,want=0,n=q+1;
   for(let left=Q;left;left&=left-1){
    const j=bit(left&-left), u=D&reachBits[j], a=pop[u];
    if(!a)return;
    if(a<n){pos=j;n=a;want=u;if(a===1)break}
   }
   const h=1<<pos, t=1<<((r+B[pos])%p);
   for(let T=want;T;T&=T-1){
    const b=T&-T,k=bit(b);v[pos]=1<<dest[pos][k];w[pos]=(r+B[k])%p;
    perm(Q^h,D^b,weight+(pos!==k),cm|(pos===k?0:h),sm|(pos===k?0:t));
   }
 }
 perm(all,all,0,0,0);
 out.sort((a,b)=>a[2]-b[2]);
 return {out,find:(m)=>{if(!m)return out;if(!cache.has(m))cache.set(m,out.filter(x=>(x[0]&m)===m));return cache.get(m)}};
}
function audit(A,B,dist,sLo,sHi){
 const k=A.length,l=B.length, colFull=(1<<l)-1,RMax=Math.min(l,dist-2*(k-1)),opts=A.map((_,i)=>row(A,B,i,RMax));
 const colP=new Uint8Array(l), colM=new Uint8Array(l), smc=new Uint8Array(p), chosen=new Array(k), pool={};
 let nodes=0,leaves=0,affine=0,manual=0,first=null, trades=[];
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
   leaves++;
   trades.push(A.flatMap(r=>B.filter(c=>G[r][c]!==G0[r][c]).map(c=>(r*p+c)*p+G[r][c])));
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
   }
   let U=0,V=0;
   for(const r of L){U|=1<<W[r];V|=1<<G[r][W[r]]}ok.equal(U,F);ok.equal(V,F);
   if(!first)first=[G.map(r=>Array.from(r)),Array.from(W)];
   if(!pool[sm])pool[sm]={n:0,af:0,fr:{}};
   const t=pool[sm];t.n++;t.af+=good;
   const z=chosen.map(v=>v[2]).sort((a,b)=>a-b).join('');t.fr[z]=(t.fr[z]||0)+1;
 }
 function node(Q,volume,CM,SM){
   nodes++;
   const pc=pop[CM],ps=pop[SM],nr=pop[Q],left=dist-volume;
   if(left<2*nr||left>RMax*nr||ps>sHi)return;
   let cc=0,ss=0;
   for(const m of colM)cc+=m===1;
   for(const m of smc)ss+=m===1;
   if(left<2*(l-pc)+cc||left<2*Math.max(0,sLo-ps)+ss)return;
   if(!Q){if(volume===dist&&CM===colFull&&ps>=sLo)finish(SM);return}
   const forced=new Uint16Array(k), hi=left-2*(nr-1);
   for(const c of B.keys())for(let T=colP[c]&Q;T;T&=T-1)forced[bit(T&-T)]|=1<<c;
   let best=null,j=-1;
   for(let T=Q;T;T&=T-1){
     const i=bit(T&-T), cand=[];
     for(const v of opts[i].find(forced[i])){
       if(v[2]>hi)break;
       if(pop[SM|v[1]]>sHi)continue;
       let good=true;for(let c=0;c<l;c++)if(colP[c]&v[3][c]){good=false;break}
       if(good)cand.push(v);
       if(best&&cand.length>=best.length)break;
     }
     if(!cand.length)return;
     if(!best||cand.length<best.length){best=cand;j=i;if(cand.length===1)break}
   }
   for(const v of best){
     chosen[j]=v;
     for(let c=0;c<l;c++){colP[c]|=v[3][c];colM[c]+=(v[0]>>c)&1}
     for(let T=v[1];T;T&=T-1)smc[bit(T&-T)]++;
     node(Q^(1<<j),volume+v[2],CM|v[0],SM|v[1]);
     for(let c=0;c<l;c++){colP[c]^=v[3][c];colM[c]-=(v[0]>>c)&1}
     for(let T=v[1];T;T&=T-1)smc[bit(T&-T)]--;
   }
 }
 node((1<<k)-1,0,0,0);
 ok.equal(affine+manual,leaves);
 return {leaves,affine,manual,pool,nodes,first,trades};
}

const six=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]],mod=x=>(x+11*p)%p;
function key(w){return w.slice().sort((a,b)=>a-b).join(',')}
function triples(t){
 return t.map(n=>[Math.floor(n/(p*p)),Math.floor(n/p)%p,mod(-(n%p))]);
}
function entries(t){
 return t.map(n=>[Math.floor(n/p),n%p]);
}
function catalog(m){
 let norm=[], counts=[],nodes=0;
 for(let r=3;3*r<=m+2;r++){
  for(let c=r;2*c+r<=m+2;c++){
    const sHi=Math.min(p,Math.floor(m/2),m+2-r-c);
    if(c>sHi)continue;
    let nn=0;
    for(const A of masks(r,true))for(const B of masks(c,false)){
      const o=audit(A,B,m,c,sHi);nn+=o.trades.length;nodes+=o.nodes;
      for(const t of o.trades)norm.push(t);
    }
    counts.push([r,c,nn]);
  }
 }
 const seen=new Map(), orbits=[];
 for(const t of norm){
  if(seen.has(key(t)))continue;
  const Z=triples(t),O=new Map();
  for(const [i,j,k] of six)for(let a=1;a<p;a++)for(const x of L)for(const y of L){
    const v=Z.map(u=>((mod(a*u[i]+x)*p+mod(a*u[j]+y))*p+mod(-a*u[k]+x+y)));
    O.set(key(v),v);
  }
  const q=[t,O.size];
  for(const [k,v] of O){ok.ok(!seen.has(k));seen.set(k,v)}
  orbits.push(q);
 }
 const all=Array.from(seen.values(),v=>({entries:entries(v), mask:v.reduce((b,x)=>b|(1n<<BigInt(Math.floor(x/p))),0n)}));
 return {m,nodes,counts,normal:norm.length,orbits,all};
}
function verify(A,B){
 const G=L.map(r=>Uint8Array.from(L,c=>(r+c)%p)), W = new Array(p);
 const entries=[...A.entries,...B.entries];
 for(const [x,s] of entries)G[Math.floor(x/p)][x%p]=s;
 for(const r of L){let a=0,b=0;for(const c of L){a|=1<<G[r][c];b|=1<<G[c][r]}ok.equal(a,F);ok.equal(b,F)}
 const rbs=L.map(r=>G[r].reduce((m,s)=>m|(1<<s),0));ok.ok(rbs.every(x=>x===F));
 let affine=false;
 for(let d=1;d<=9;d++){
  let blocks=0;
  for(const [x] of entries){const r=Math.floor(x/p), c=x%p;blocks|=1<<mod(c-d*r)}
  if(blocks===F)continue;
  const b=bit((F^blocks)&-(F^blocks));
  for(const r of L){W[r]=(r*d+b)%p;ok.equal(G[r][W[r]],(r+W[r])%p)}
  affine=true;break;
 }
 if(!affine){
  // Column-major independent transversal verification for exceptional supports.
  function seek(c,R,S){
    if(c===p)return true;
    for(let m=R;m;m&=m-1){
      const b=m&-m,r=bit(b),s=1<<G[r][c];
      if(!(s&S))continue;
      W[r]=c;if(seek(c+1,R^b,S^s))return true;
    }
    return false;
  }
  ok.ok(seek(0,F,F),JSON.stringify(G.map(t=>Array.from(t))));
 }
 let cols=0,syms=0; for(const r of L){cols|=1<<W[r];syms|=1<<G[r][W[r]]}
 ok.equal(cols,F);ok.equal(syms,F);
 return affine ? null : [entries,W.slice()];
}
const ms=process.argv.slice(2).map(Number), cs={};
for(const m of ms){
  if(cs[m])continue;
  const q=catalog(m);cs[m]=q;
  console.log(JSON.stringify({m,nn:q.normal,all:q.all.length,classes:q.orbits.map(a=>a[1]),counts:q.counts,nodes:q.nodes}));
}
for(const a of ms)for(const b of ms)if(a<=b&&a+b>=22&&a+b<=24){
 const A=cs[a], B=cs[b];
 let global=0,totals=[];
 for(const [t,orbit] of A.orbits){
   const m=t.reduce((v,x)=>v|(1n<<BigInt(Math.floor(x/p))),0n), e=entries(t);
   let n=0,af=0,firstException=null;
   for(const c of B.all)if(!(m&c.mask)){
     n++;const x=verify({entries:e},c);
     if(!x)af++;
     else if(!firstException)firstException=x;
   }
   totals.push({orbit,n,af,...(firstException?{firstException}:{})});global+=orbit*n;
 }
 if(a===b){ok.equal(global%2,0);global/=2}
 console.log(JSON.stringify({a,b,totals,global}));
}
