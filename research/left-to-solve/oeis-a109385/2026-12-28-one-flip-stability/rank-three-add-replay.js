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

function popTable(h){
  const a=new Uint8Array(1<<h);for(let m=1;m<a.length;m++)a[m]=a[m&(m-1)]+1;return a;
}
let allNeighborhoods=0,nontrivialSmall=0,worstSlack=Infinity;
for(let h=0;h<=7;h++){
  const reg=(1<<h)-1,pop=popTable(h),edge=[],adj=new Int32Array(h),cl=new Uint8Array(1<<h);cl[0]=1;
  const L=Array.from({length:1<<h},(_,m)=>31-Math.clz32(m&-m));
  for(let i=0;i<h;i++)for(let j=i+1;j<h;j++)edge.push([i,j]);
  for(let g=0;g<1<<edge.length;g++){
    adj.fill(0);let m=g;
    while(m){
      const p=m&-m,[i,j]=edge[31-Math.clz32(p)];adj[i]|=1<<j;adj[j]|=1<<i;m^=p;
    }
    const missing=edge.length-popCount(g);
    let phi=0;
    for(let s=1;s<=reg;s++){
      const i=L[s],r=s&(s-1);
      cl[s]=cl[r]&&(adj[i]&r)===r;
      if(!cl[s]||pop[s]<2||pop[s]>5)continue;
      if(pop[s]===5)phi+=10;
      else{
        let t=s,ext=reg^s;
        while(t&&ext){ext&=adj[L[t]];t&=t-1;}
        if(!ext)phi+=60/(pop[s]+1);
      }
    }
    const bound=30+(h>=5?30:0)+20*Number(C(h,5))+30*missing;
    assert(phi<=bound);worstSlack=Math.min(worstSlack,bound-phi);
    allNeighborhoods++;if(missing<=3&&h>=4)nontrivialSmall++;
  }
}
function popCount(n){let s=0;while(n){s++;n&=n-1;}return s;}
console.log('all labeled link-neighborhood graphs h<=7',JSON.stringify({allNeighborhoods,nontrivialSmall,worstSlack}));
let roster=0,shifts=0;
for(let n=2;n<=12;n++){
  const [max,G]=opt(n);roster+=G.length;
  for(const g of G)for(let t=0;t<=n;t++)if(!g.some(([a,b])=>a<=t&&t<=b)){
    assert(t<=3||n-t<=3);shifts++;
  }
}
console.log('exact symmetric optimizer roster n<=12',JSON.stringify({roster,shifts}));
function graphCalc(n,rank,mask,r){
  const v=n-3,K=r+2,reg=(1<<n)-1,indices=new Map(rank.map((x,j)=>[x,j]));
  const mA=new Set(),A=[],links=Array.from({length:n},()=>new Int32Array(n)),pop=popTable(n);
  for(let j=0;j<rank.length;j++)if(mask>>BigInt(j)&1n){
    const X=rank[j],bs=[];for(let q=X;q;q&=q-1)bs.push(31-Math.clz32(q&-q));
    A.push(bs);mA.add(X);
    for(let i=0;i<3;i++){
      const a=bs[i],b=bs[(i+1)%3],c=bs[(i+2)%3];
      links[a][b]|=1<<c;links[a][c]|=1<<b;
    }
  }
  const N=new Int32Array(5);
  for(let s=0;s<=reg;s++)if(pop[s]===4){
    let d=0;for(let t=s;t;t&=t-1)if(mA.has(s^(t&-t)))d++;
    N[d]++;
  }
  const [,,N2,N3,N4]=N,N1=N[1],M=A.length;
  assert.equal(N1+2*N2+3*N3+4*N4,v*M);
  const cl=links.map((a,i)=>{
    const w=new Uint8Array(reg+1);w[0]=1;
    for(let s=1;s<=reg;s++){
      if(s>>i&1)continue;
      const k=31-Math.clz32(s&-s),rest=s&(s-1);w[s]=w[rest]&&(a[k]&rest)===rest;
    }
    return w;
  });
  let P1=0,P2=0,P2large=0,P2small=0,Nplus=0,Nhigh=0,Nlo1=0,B=0,M0=0,UR=0,fullStars=0,J0=0;
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
    const H=links[a][b],h=pop[H];
    if(!h)continue;Nplus++;if(h===1){Nlo1++;continue;}
    assert.equal(H,links[b][a]);
    if(h>=K){Nhigh++;fullStars+=Number(C(h,K));}
    const size=Math.min(K,h);
    for(let s=H;s;s=(s-1)&H)if(pop[s]===size){
      if(cl[a][s]||cl[b][s])J0++;else P1++;
    }
    for(const i of [a,b]){
      for(let q=H;q;q&=q-1){
        const u=31-Math.clz32(q&-q);
        B+=pop[(q&(q-1))&~links[i][u]];
      }
    }
  }
  assert.equal(B,2*N2+3*N3);
  for(let i=0;i<n;i++)for(let s=1;s<=reg;s++)if(cl[i][s]&&pop[s]>=3&&pop[s]<=K+1){
    if(pop[s]===K+1){P2++;P2large++;continue;}
    let q=s,ext=(reg^s)&~(1<<i);
    while(q&&ext){ext&=links[i][31-Math.clz32(q&-q)];q&=q-1;}
    if(!ext){P2++;P2small++;}
  }
  for(const a of A){
    const s=(1<<a[0])|(1<<a[1])|(1<<a[2]),dirs=[];
    for(let i=0;i<3;i++){
      const x=a[i],y=a[(i+1)%3],z=a[(i+2)%3];
      if(!(links[x][y]&links[x][z]))M0++;
      dirs.push(links[y][z]&~s);
    }
    for(let m=1;m<8;m++){
      let ext=reg;
      for(let i=0;i<3;i++)if(m>>i&1)ext&=dirs[i];
      const d=Number(C(pop[ext],r+1));
      UR+=(pop[m]&1)?d:-d;
    }
  }
  assert(M0*v<=3*N1+6*N2+6*N3);
  assert(3*UR>=K*fullStars);
  assert(P2large*(r+3)<=2*fullStars);
  // Compare the exact score formula with every inequality used in the manuscript.
  const d=Number(C(v-1,r)),R=M*Number(C(v,r+1))-d*(N1+N2+N3+N4);
  const delta=R+M0-2*Nplus+P1+P2-UR;
  const bound3=3*(R+M0-Nplus-Nlo1-Nhigh+P2)-(r-1)*fullStars;
  assert(3*delta<=bound3);
  if(r===3){
    assert.equal(4*R+d*(3*N1+2*N2+N3),0);
    assert(3*P2<=3*(Nplus+Nhigh)+2*fullStars+3*B/2);
  }
  if(r>=4){
    let max=0;
    for(let k=1;k<=r;k++)max=Math.max(max,Number(C(v,k))/Number(C(k+2,2)));
    assert(P2small<=3*M*max+1e-8);
  }
  return {delta,high:Nhigh,M0,UR,N1,N2,N3,N4,B,P2,P2large,P2small,fullStars};
}
let seed=668342497;
function pattern(rank,mode,k){
  let m=0n;
  for(let j=0;j<rank.length;j++){
    seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;
    const x=rank[j];
    const b=mode===0?((seed>>>0)%100<k):mode===1?((x&1)!==0):
      mode===2?((pop(x&0x2aaa)%2)===0):true;
    if(b)m|=1n<<BigInt(j);
  }
  return m;
}
let literal=0,optimalEdits=0,allSmall=0,positiveOff=0,hasHigh=0,hasClique=0,hasMarks=0,rankThreeR3=0,rankThreeR4=0,prod=0;
for(let n=5;n<=12;n++){
  const [max,G]=opt(n),todo=new Map();
  for(let r=1;r<=n-4;r++){
    let p=6;for(let t=4;t<=4+r;t++)p|=1<<t;
    if(n<=10)todo.set(p,false);
  }
  for(const g0 of G)for(const g of [g0,g0.map(([a,b])=>[n-b,n-a]).reverse()]){
    if(!g.some(([a,b])=>a===1&&b===2))continue;
    const right=g.find(([a,b])=>a===4);if(!right||right[1]===4)continue;
    let p=0;for(const [a,b] of g)for(let t=a;t<=b;t++)p|=1<<t;todo.set(p,true);
  }
  for(const [p,optimal] of todo){
    let r=0;while(4+r<n&&(p>>(5+r)&1))r++;
    const f=makeFaceFixture(n,p,3),base=f.literal(0n);
    if(optimal)assert.equal(BigInt(base),max);
    const masks=new Set([0n]);
    if(n===5)for(let m=0;m<1<<f.rank.length;m++)masks.add(BigInt(m)); 
    else{
      for(let k=1;k<=16;k++)masks.add(pattern(f.rank,0,k*6));
      for(let mode=1;mode<=3;mode++)masks.add(pattern(f.rank,mode,0));
    }
    for(const m of masks){
      const x=graphCalc(n,f.rank,m,r);
      assert.equal(f.literal(m)-base,x.delta);
      literal++;if(n===5)allSmall++;if(x.high)hasHigh++;if(x.P2)hasClique++;
      if(x.B)hasMarks++;if(r===3)rankThreeR3++;if(r===4)rankThreeR4++;
      prod+=x.P2large;
      if(optimal){optimalEdits++;assert(x.delta<=0);}
      else if(x.delta>0)positiveOff++;
    }
  }
}
console.log('exact link geometry versus literal prime counts',JSON.stringify({literal,optimalEdits,allSmall,positiveOff,hasHigh,hasClique,hasMarks,rankThreeR3,rankThreeR4,prod}));
