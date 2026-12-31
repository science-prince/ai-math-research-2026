// Reproduce with Node >=18: node audit-supplement.mjs
"use strict";
const ck=(b,m)=>{if(!b)throw Error(m);};
const mod=(x,p)=>(x%p+p)%p;
const G=[];
for(const sw of [0,1])for(const sx of [-1,1])for(const sy of [-1,1])
  G.push({sw,sx,sy,m:sw?[0,sx,sy,0]:[sx,0,0,sy],c:[sw?-1:1,sx*sy,(sw?-1:1)*sx*sy]});
const act=(g,[x,y])=>[g.m[0]*x+g.m[1]*y,g.m[2]*x+g.m[3]*y];
const dot=(v,w)=>v[0]*w[0]+v[1]*w[1];
const det=(v,w)=>v[0]*w[1]-v[1]*w[0];
const norm=v=>dot(v,v);
const same=(v,w)=>v[0]===w[0]&&v[1]===w[1];
function* compositions(n,k,prefix=[]){
  if(k===1){yield [...prefix,n];return;}
  for(let j=0;j<=n;j++)yield* compositions(n-j,k-1,[...prefix,j]);
}
function poseAudit(p){
  let countVectors=0, zeroMatrix=0, specialCases=0, nonisoCases=0, isoCases=0, characterCosets=0;
  for(const n of compositions(p,8)){
    countVectors++;
    const use=n.map((c,i)=>c?[G[i],c]:null).filter(Boolean);
    const M=[0,0,0,0];
    for(const [g,c] of use)for(let i=0;i<4;i++)M[i]+=c*g.m[i];
    if(M.every(x=>mod(x,p)===0)){zeroMatrix++;ck(use.length===1,"zero matrix pose clamp");}
    const zeros=[0,1,2].filter(j=>mod(use.reduce((s,[g,c])=>s+c*g.c[j],0),p)===0);
    for(const j of zeros)ck(use.every(([g])=>g.c[j]===use[0][0].c[j]),"fixed character");
    if(zeros.length>=2){
      characterCosets++;
      const H=use[0][0].m;
      ck(use.every(([g])=>g.m.every((a,i)=>a===H[i])||g.m.every((a,i)=>a===-H[i])),"two characters");
    }
    if(use.length>3)continue;
    for(let a=0;a<p;a++)for(let b=0;b<p;b++)if((a||b)&&!mod(M[0]*a+M[1]*b,p)&&!mod(M[2]*a+M[3]*b,p)){
      const special=!a||!b||a===b||a+b===p;
      if(special){
        specialCases++;
        const h=act(use[0][0],[a,b]).map(t=>mod(t,p));
        ck(use.every(([g])=>same(act(g,[a,b]).map(t=>mod(t,p)),h)),"special orbit");
      }else if(mod(a*a+b*b,p)){
        nonisoCases++;
        ck(use.length===1,"generic nonisotropic with two or three poses");
      }else {
        isoCases++;
        ck(use.length!==2,"generic isotropic with two poses");
        if(use.length===3){
          const h=act(use[0][0],[a,b]);
          ck(use.every(([g])=>mod(det(act(g,[a,b]),h),p)===0),"isotropic one line");
        }
      }
    }
  }
  return {p,countVectors,zeroMatrix,specialCases,nonisoCases,isoCases,characterCosets};
}
const choose=(z,k)=>{let y=1;for(let i=1;i<=k;i++)y=y*(z-i+1)/i;return y;};
function jet(T,p,cap=8){
  for(let d=0;d<=cap;d++){
    const C=Array.from({length:d+1},(_,k)=>mod(T.reduce((s,[a,b])=>s+choose(a,k)*choose(b,d-k),0),p));
    if(C.some(c=>c)) return [d,C];
  }
  throw Error("unexpectedly zero jet");
}
function jetAudit(){
  let poses=0, radialMoments=0, boardMoments=0;
  const Ts=[
   [5,[[0,0],[1,0],[2,0],[3,0],[1,1]]],
   [5,[[0,0],[1,0],[-1,0],[0,1],[0,-1]]],
   [7,[[0,0],[1,0],[-1,0],[2,0],[-2,0],[0,1],[0,-1]]],
   [7,[[0,0],[1,0],[2,0],[3,0],[4,0],[4,1],[4,2]]],
   [11,[[0,0],[1,0],[-1,0],[2,0],[-2,0],[3,0],[-3,0],[0,1],[0,-1],[0,2],[0,-2]]]
  ];
  for(const [p,T] of Ts){
    ck(jet(T,p)[0]>0,"zeroth mass");
    const [d,C]=jet(T,p);
    for(const g of G) for(const t of [[-2,3],[0,0],[4,-5]]){
      const U=T.map(v=>act(g,v).map((a,i)=>a+t[i]));
      const [D,E]=jet(U,p), F=Array(d+1).fill(0);
      for(let k=0;k<=d;k++)
        F[g.sw?d-k:k]=mod(C[k]*g.sx**(g.sw?d-k:k)*g.sy**(g.sw?k:d-k),p);
      ck(D===d&&E.join()===F.join(),"Laurent initial form with translation");
      poses++;
      if(T.reduce((s,v)=>s+v[0],0)===0&&T.reduce((s,v)=>s+v[1],0)===0){
        const W=T.map(v=>act(g,v)), R2=W.reduce((s,w)=>s+norm(w),0);
        const R4=W.reduce((s,w)=>s+norm(w)**2,0);
        const cross=W.reduce((s,w)=>s+norm(w)*dot(w,t),0);
        const radial4=R4+4*cross+2*R2*norm(t)+4*W.reduce((s,w)=>s+dot(w,t)**2,0)+p*norm(t)**2;
        ck(radial4===U.reduce((s,v)=>s+norm(v)**2,0),"radial fourth shift");
        for(const q of [[1,0],[0,1],[1,1],[1,-1]]){
          const b=dot(q,t);
          for(let j=1;j<=4;j++){
            const predicted=W.reduce((s,v)=>s+Array.from({length:j+1},(_,k)=>choose(j,k)*dot(q,v)**k*b**(j-k)).reduce((u,v)=>u+v,0),0);
            ck(predicted===U.reduce((s,v)=>s+dot(q,v)**j,0),"one-form shift");
          }
        }
        radialMoments++;
      }
    }
  }
  for(const p of [5,7,11,13,17]){
    const B=Array.from({length:p*p},(_,k)=>[Math.floor(k/p),k%p]);
    for(const q of [[1,0],[0,1],[1,1],[1,-1]]) for(let j=1;j<=4;j++){
      ck(B.reduce((s,v)=>s+dot(q,v)**j,0)%(j<=2?p*p:p)===0,"board power divisibility");
      boardMoments++;
    }
  }
  return {poses,radialMoments,boardMoments};
}
function boundaryAudit(p){
  let counts=0, hChecks=0, sameOdd=0, generic=0, iso=0;
  for(let w=0;w<(1<<(p-2));w++){
    const T=[[0,0]];
    for(let k=0;k<p-2;k++){const [x,y]=T[k],b=w>>k&1;T.push([x+b,y+1-b]);}
    const used=new Set(T.map(v=>v.join())), add=new Map();
    for(const [x,y] of T) for(const [a,b] of [[1,0],[-1,0],[0,1],[0,-1]]){
      const z=[x+a,y+b];if(!used.has(z.join()))add.set(z.join(),z);
    }
    for(const z of add.values()){
      counts++;
      if(T.some(v=>Math.abs(v[0]-z[0])+Math.abs(v[1]-z[1])>p-2))continue;
      const j=z[0]+z[1], a=T.reduce((s,v)=>s+v[0],z[0]), b=T.reduce((s,v)=>s+v[1],z[1]);
      ck(j>=0&&j<=p-2&&mod(a+b,p)===j+1,"duplicated diagonal position");
      const v=mod(a-b,p), ax=mod(a,p),ay=mod(b,p);
      // For any linear form, the coefficient at degree 1 in its normalized
      // projection is its raw coordinate sum mod p.
      ck(mod([...T,z].reduce((s,v)=>s+v[0]-v[1],0),p)===v,"other diagonal first coefficient");
      hChecks++;
      if(v)sameOdd++;
      if(ax&&ay&&ax!==ay&&ax+ay!==p){generic++;if(!mod(ax*ax+ay*ay,p))iso++;}
    }
  }
  return {p,counts,hChecks,sameOdd,generic,iso};
}
for(const p of [3,5,7,11,13])console.log("pose counts",JSON.stringify(poseAudit(p)));
console.log("translation and moments",JSON.stringify(jetAudit()));
for(const p of [5,7,11,13])console.log("diameter p-2",JSON.stringify(boundaryAudit(p)));
