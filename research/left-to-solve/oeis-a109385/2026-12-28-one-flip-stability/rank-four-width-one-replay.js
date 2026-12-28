'use strict';
const assert=require('node:assert/strict');
function C(n,k){
  if(k<0||k>n)return 0n;let x=1n;
  for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);
  return x;
}
function runs(profile,n){
  const g=[];
  for(let i=0;i<=n;i++)if(profile>>i&1){
    const a=i;while(i<n&&(profile>>(i+1)&1))i++;
    g.push([a,i]);
  }
  return g;
}
function w(n,a,b){return C(n,a)*C(n-a,b-a);}
function score(g,n){return g.reduce((x,[a,b])=>x+w(n,a,b),0n);}
function opt(n){
  const D=[],P=[];
  for(let b=0;b<=n;b++){
    D[b]=b?D[b-1]:0n;P[b]=[-1];
    for(let a=0;a<=b;a++){
      const q=w(n,a,b)+(a>1?D[a-2]:0n);
      if(q>D[b]){D[b]=q;P[b]=[a];}
      else if(q===D[b])P[b].push(a);
    }
  }
  function ls(b){
    if(b<0)return [[]];
    return P[b].flatMap(a=>a<0?ls(b-1):ls(a-2).map(l=>[...l,[a,b]]));
  }
  const g=ls(n);
  for(const y of g)assert.equal(score(y,n),D[n]);
  if(n<=10){
    const e=[];
    for(let p=0;p<(2<<n);p++){
      const y=runs(p,n),s=score(y,n);
      assert(s<=D[n]);
      if(s===D[n])e.push(JSON.stringify(y));
    }
    assert.deepEqual(e.sort(),g.map(y=>JSON.stringify(y)).sort());
  }
  return [D[n],g];
}
function pop(x){let s=0;while(x){x&=x-1;s++;}return s;}

function makeFaceFixture(n,profile,t){
  const rank=[];
  for(let x=0;x<1<<n;x++)if(pop(x)===t)rank.push(x);
  const live=new Map(rank.map((x,j)=>[x,1n<<BigInt(j)])),bases=[],all=[];
  const powers=Array.from({length:n},(_,i)=>3**i);
  for(let k=0;k<3**n;k++){
    const parents=[];let L=0,U=0,q=k;
    for(let i=0;i<n;i++){
      const d=q%3;q=(q-d)/3;
      if(d===1)L|=1<<i;if(d!==0)U|=1<<i;
      if(d!==2)parents.push(k+(2-d)*powers[i]);
    }
    let valid=true;const b=pop(U),a=pop(L);
    for(let j=a;j<=b;j++)if(j!==t&&!(profile>>j&1)){valid=false;break;}
    if(!valid){all.push(null);continue;}
    let need=0n;
    if(a<=t&&t<=b){
      const free=U^L;
      for(let z=free;;z=(z-1)&free){
        if(pop(z)+a===t)need|=live.get(z|L);
        if(!z)break;
      }
    }
    const obj={need,parents};bases.push(obj);all.push(obj);
  }
  const grouped=bases.map(({need,parents})=>[need,parents.filter(k=>all[k]!==null).map(k=>all[k].need)]);
  function literal(mask){
    let s=0;for(const [need,parents] of grouped)
      if((need&mask)===need&&parents.every(p=>(p&mask)!==p))s++;
    return s;
  }
  function allScores(){
    assert(rank.length<=21);
    const dim=rank.length,tab=new Int32Array(1<<dim);
    let terms=0;
    for(const [need,parents] of grouped){
      if(parents.includes(need))continue;
      const idx=[Number(need)],sgn=[1];
      for(const p of new Set(parents)){
        const pp=Number(p);
        for(let j=idx.length-1;j>=0;j--){idx.push(idx[j]|pp);sgn.push(-sgn[j]);}
      }
      for(let j=0;j<idx.length;j++)tab[idx[j]]+=sgn[j];
      terms+=idx.length;
    }
    assert(terms<2**31);
    for(let b=1;b<tab.length;b<<=1)for(let i=0;i<tab.length;i+=b<<1)
      for(let j=i;j<i+b;j++)tab[j+b]+=tab[j];
    return {tab,terms};
  }
  return {rank,literal,allScores};
}

function bits(n){const out=[];for(let m=n;m;m&=m-1)out.push(31-Math.clz32(m&-m));return out;}
function cliqueWalk(adj,L,visit){
  const all=(1<<adj.length)-1;
  function loop(s,k,remaining,ext){
    for(let m=remaining;m;){
      const p=m&-m,i=31-Math.clz32(p);m^=p;
      const ne=ext&adj[i],ns=s|p,nk=k+1;
      visit(ns,nk,ne);
      if(nk<L)loop(ns,nk,m&ne,ne);
    }
  }
  loop(0,0,all,all);
}
function local(h,absent){
  const adj=Array.from({length:h},(_,i)=>((1<<h)-1)^(1<<i));
  for(const [u,v] of absent){adj[u]^=1<<v;adj[v]^=1<<u;}
  const K6=60*(2/3),w=[0,0,840/3,840/4,840/5,840/6,840/7,840/8];
  let s6=0,s7=0;
  cliqueWalk(adj,7,(s,k,ne)=>{
    if(k>=2){
      if(k<=6&&(k===6||!ne))s6+=w[k];
      if(k<=7&&(k===7||!ne))s7+=w[k];
    }
  });
  const b6=560+(h>=6?280:0)+140*Number(C(h,6))+420*absent.length,
    b7=560+(h>=7?280:0)+210*Number(C(h,7))+1680*absent.length;
  assert(s6<=b6);assert(s7<=b7);
}
let localCases=0;
for(let h=0;h<=10;h++){
  const E=[];for(let a=0;a<h;a++)for(let b=a+1;b<h;b++)E.push([a,b]);
  function rec(k,remain,x){
    local(h,x);localCases++;
    if(!remain)return;
    for(let i=k;i<E.length;i++)rec(i+1,remain-1,[...x,E[i]]);
  }
  rec(0,h<=6?E.length:3,[]);
}
const tally={lim:136,profiles:0,width1:0,maxWidth1Position:0,n15Profiles:0,n15False:0,n16Residual:0};
for(let n=2;n<=tally.lim;n++){
  const [max,G]=opt(n);tally.profiles+=G.length;
  for(const g of G){
    if(n<=15)tally.n15Profiles++;
    for(let t=0;t<=n;t++)if(!g.some(([a,b])=>a<=t&&t<=b)){
      if(n<=15){assert(t<=4||n-t<=4);tally.n15False++;}
      if(n===16&&t>=5&&n-t>=5)tally.n16Residual++;
    }
    for(let j=0;j+1<g.length;j++){
      const [a,b]=g[j],[c,d]=g[j+1];if(c!==b+2)continue;
      for(const [u,v,l,r] of [[b+1,n-b-1,b-a,d-c],[n-b-1,b+1,d-c,b-a]]){
        if(l!==1||r===0)continue;
        tally.width1++;tally.maxWidth1Position=Math.max(tally.maxWidth1Position,u);
        assert(u<=4);
      }
    }
  }
}
console.log('exact local inequalities and width-one profile geometry',JSON.stringify({localCases,...tally}));
function graph4(n,rank,mask,r){
  const u=4,v=n-u,K=r+2,d=Number(C(v-1,r)),all=(1<<n)-1;
  const A=[],truth=new Set(),lower=new Map();
  const linkRaw=new Map(), rejected=new Map();
  for(let j=0;j<rank.length;j++)if(mask>>BigInt(j)&1n){
    const X=rank[j],bs=bits(X);
    A.push(X);truth.add(X);
    for(const i of bs){
      const S=X^(1<<i);lower.set(S,(lower.get(S)||0)|(1<<i));
    }
    for(let i=0;i<u;i++)for(let j=i+1;j<u;j++){
      const x=bs[i],y=bs[j],Q=X^(1<<x)^(1<<y);
      let a=linkRaw.get(Q);if(a===undefined){a=new Int32Array(n);linkRaw.set(Q,a);}
      a[x]|=1<<y;a[y]|=1<<x;
    }
  }
  const M=A.length,N=new Int32Array(6);
  for(let t=0;t<=all;t++)if(pop(t)===5){
    let j=0;for(const i of bits(t))if(truth.has(t^(1<<i)))j++;N[j]++;
  }
  assert.equal(N.reduce((a,x,j)=>a+x*j,0),v*M);
  let B=0,M0=0,P2=0,top=0,ord=0,reject=0,UR=0;
  let numFull=0,Nhigh=0,Nlow1=0,P1gross=0;
  for(const [S,H] of lower){
    const h=pop(H);
    if(h===1)Nlow1++;
    if(h>=K){numFull+=Number(C(h,K));Nhigh++;}
    if(h>=2)P1gross+=Number(C(h,Math.min(h,K)));
  }
  for(const [Q,a] of linkRaw){
    for(let i=0;i<n;i++)if(a[i]){
      const H=a[i];
      for(let w=H;w;w&=w-1){
        const z=31-Math.clz32(w&-w);
        B+=pop((w&(w-1))&~a[z]);
        if(z>i&&!(a[z]&a[i]))M0++;
      }
    }
    cliqueWalk(a,K+1,(s,k,ext)=>{
      if(k<3)return;
      if(k===K+1||!ext){P2++;if(k===K+1)top++;else ord++;}
      for(const i of bits(s)){
        const S=Q|(1<<i),h=pop(lower.get(S));
        if(k-1===Math.min(h,K)){
          let rj=rejected.get(S);if(!rj){rj=new Set();rejected.set(S,rj);}
          rj.add(s^(1<<i));
        }
      }
    });
  }
  for(const m of rejected.values())reject+=m.size;
  for(const X of A){
    const dirs=bits(X).map(i=>lower.get(X^(1<<i))&~X);
    for(let e=1;e<16;e++){
      let s=all;for(const i of bits(e))s&=dirs[i];
      UR+=(pop(e)&1?1:-1)*Number(C(pop(s),r+1));
    }
  }
  const D=N.reduce((w,x,j)=>j?w+x*(5-j):w,0);
  assert.equal(B,N.reduce((w,x,j)=>w+x*Number(C(j,2))*(5-j),0));
  assert(v*M0<=12*D);assert(B<=6*D);
  assert(4*UR>=K*numFull);assert((r+3)*top<=3*numFull);
  const R=M*Number(C(v,r+1))-d*N.slice(1).reduce((x,y)=>x+y,0);
  const delta=R+M0-3*lower.size+P1gross-reject+P2-UR;
  const bd=4*(R+M0-2*lower.size-Nlow1-Nhigh+P2)-(K-4)*numFull;
  assert(4*delta<=bd);
  if(r===4)assert(6*P2<=6*(2*lower.size+Nhigh)+3*numFull+3*B);
  if(r===5)assert(4*P2<=4*(2*lower.size+Nhigh)+3*numFull+8*B);
  return {delta,B,M0,P2,top,ord,reject,numFull,D};
}
let seed=1765503213;
function sample(rank,pct,mode){
  let m=0n;
  for(let j=0;j<rank.length;j++){
    seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;
    const x=rank[j];
    const take=mode===0?((seed>>>0)%100<pct):mode===1?((x&3)===3):
      mode===2?(pop(x&0xaaaa)%2===0):true;
    if(take)m|=1n<<BigInt(j);
  }
  return m;
}
const replay={literal:0,optimizers:0,n13Literal:0,width4:0,width5:0,
  marks:0,dense:0,exactRejections:0,highCrossings:0,maxPositiveOff:0};
for(let n=8;n<=20;n++){
  const [max,G]=opt(n),todo=new Map();
  if(n<=10)for(let r=1;r<=n-5;r++){
    let p=12;for(let q=5;q<=5+r;q++)p|=1<<q;todo.set(p,false);
  }
  for(const g0 of G)for(const g of [g0,g0.map(([a,b])=>[n-b,n-a]).reverse()]){
    if(!g.some(([a,b])=>a===2&&b===3))continue;
    const right=g.find(([a,b])=>a===5);if(!right||right[1]===5)continue;
    let p=0;for(const [a,b] of g)for(let t=a;t<=b;t++)p|=1<<t;todo.set(p,true);
  }
  for(const [p,optimal] of todo){
    let r=0;while(5+r<n&&(p>>(6+r)&1))r++;
    const rank=[];for(let x=0;x<1<<n;x++)if(pop(x)===4)rank.push(x);
    const literal=n<=10||n===13?makeFaceFixture(n,p,4):null;
    const base=literal?literal.literal(0n):0;
    if(optimal&&literal)assert.equal(BigInt(base),max);
    const todo=new Set([0n]);
    for(let i=1;i<=12;i++)todo.add(sample(rank,8*i,0));
    for(let mode=1;mode<=3;mode++)todo.add(sample(rank,0,mode));
    for(const m of todo){
      const a=graph4(n,rank,m,r);
      if(literal){
        assert.equal(a.delta,literal.literal(m)-base);replay.literal++;
        if(n===13)replay.n13Literal++;
      }
      if(optimal){
        assert(a.delta<=0);replay.optimizers++;
        if(r===4)replay.width4++;if(r===5)replay.width5++;
      }else replay.maxPositiveOff=Math.max(replay.maxPositiveOff,a.delta);
      if(a.B)replay.marks++;if(a.numFull)replay.dense++;
      replay.exactRejections+=a.reject;replay.highCrossings+=a.top;
    }
  }
}
console.log('exact rank-four link counts compared with literal faces',JSON.stringify(replay));
