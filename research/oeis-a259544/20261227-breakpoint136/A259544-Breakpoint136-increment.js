"use strict";
// Incremental exact replay: seven-point spans 127..136 and eight span <=214.

function pairs(a){
 const out=[[0,0]];
 for(const a0 of a){const l=out.length;for(let j=0;j<l;j++){const [s,k]=out[j];out.push([s+a0,k+1]);}}
 return out
}
function prepare(a,K){
 const S=K===4?12:60,P=pairs(a);
 const ksum=Array(K+1).fill(0n);
 for(const [s,k] of P){const m=1n<<BigInt(s);if(ksum[k]&m)return null;ksum[k]|=m}
 const stats=[0,0];
 const tab=Array.from({length:5},()=>[]);
 const layers=Array.from({length:5},()=>[]);
 for(let r=0;r<=4;r++){
  for(let j=Math.max(1,r);j<=Math.min(K,r+a.length);j++){
   const g=S/j;
   let v=0n;for(const[s,k] of P){if(k===j-r)v|=1n<<BigInt(s*g);}
   layers[r].push([g,v]);
  }
 }
 const block=(r,s)=>{const known=tab[r][s];if(known!==undefined)return known;
  stats[0]++;
  let acc=0n;
  for(const [g,v] of layers[r]){const m=v<<BigInt(s*g);if(m&acc){stats[1]++;return tab[r][s]=0n;}acc|=m;}
  return tab[r][s]=acc;
 };
 const v0=block(0,0);return v0?[v0,block,stats]:null;
}
function probe7(W,K,accept,DL=3,DU=Math.floor(W/2)){
 let anchors=0, goodAnch=0, allV=0, allEdge=0,tri=0,found=[],nc=0,m=0,mt=0;
 const now=Date.now(); let dstat=[];
 for(let d=DL;d<=DU;d++){
 let old=[anchors,goodAnch,allV,allEdge,tri,nc,m,mt];
 for(let b=1;b<=d-2;b++)for(let c=b+1;c<d;c++){
  anchors++;const P=prepare([0,b,c,d],K);if(!P)continue;
  goodAnch++;const [v0,B,stats]=P;
  let V=[],M=[];
  for(let x=d+1;x<=W;x++){const u=B(1,x);if(u && !(u&v0)){V.push(x);M.push(u);}}
  allV+=V.length;
  for(let i=0;i<V.length;i++){
   const x=V[i],m0=M[i]|v0;let J=[],Jmask=[],JP=[];
   for(let j=i+1;j<V.length;j++){
    const y=V[j],v=M[j];if(v&m0)continue;
    const u=B(2,x+y);if(!u||u&(v|m0))continue;
    J.push(j);Jmask.push(u|v);JP.push(v0|v|u|M[i]); allEdge++;
   }
   for(let k=0;k<J.length;k++)for(let l=k+1;l<J.length;l++){
    const y=V[J[k]],z=V[J[l]];if(z<2*d||z<127)continue;
    tri++;
    if(Jmask[k]&Jmask[l])continue;
    const m2=JP[k]|Jmask[l], q=B(2,y+z);
    if(!q||q&m2)continue;
    const r=B(3,x+y+z);
    if(!r||r&(m2|q))continue;
    nc++;accept([0,b,c,d,x,y,z]);
   }
  }
  m+=stats[0];mt+=stats[1];
 }
 dstat.push([d,...[anchors,goodAnch,allV,allEdge,tri,nc,m,mt].map((v,i)=>v-old[i])]);
 }
 return {W,K,anchors,goodAnch,allV,allEdge,tri,nc,m,mt,found,dstat,ms:Date.now()-now};
}
function stateFor(max=214){
 const nkey=max*840+1,hits=new Uint32Array(nkey),S=new Int32Array(128),sz=new Uint8Array(128),idx=new Uint8Array(128);
 const w1=new Int32Array(128),w2=new Int32Array(128);
 const order=[0];let epochs=0;
 for(let m=1;m<128;m++){sz[m]=sz[m>>1]+(m&1);idx[m]=Math.clz32(m&-m)^31;order.push(m);}
 order.sort((a,b)=>sz[a]-sz[b]);
 for(let m=0;m<128;m++){w1[m]=m?840/sz[m]:0;w2[m]=840/(1+sz[m]);}
 const stat={passesK4:0,exact7:0,replayKeys:0,goodAppends:0,hist:{},lengths:{},profiles:{}};
 const fresh=()=>{epochs+=256;if(epochs>4000000000){hits.fill(0);epochs=256;}return epochs;}
 function accept(a){
  ++stat.passesK4;
  const D=a[6], e0=fresh();
  S[0]=0;
  for(let m=1;m<128;m++){
    S[m]=S[m&(m-1)]+a[idx[m]];
    const k=S[m]*w1[m];
    if(hits[k]===e0)return;
    hits[k]=e0;
  }
  const r=a.map(v=>D-v).reverse();
  if(a[3]*2===D){
    let t=0;while(t<7&&a[t]===r[t])t++;
    if(t===7)throw Error('symmetric valid seven');if(a[t]>r[t])return;
  }
  stat.exact7+=2;
  stat.hist[D]=(stat.hist[D]??0)+2;
  for(let flip=0;flip<=1;flip++){
    const t=fresh(), ss=flip?r:a;
    for(let m=1;m<128;m++){
      const sm=flip?sz[m]*D-S[m]:S[m];
      hits[sm*w1[m]]=t;
    }
    for(let w=D+1;w<=max;w++){
      const marker=t+w+1;let ok=true;
      for(const m of order){
        ++stat.replayKeys;
        const sm=flip?sz[m]*D-S[m]:S[m];
        const key=(sm+w)*w2[m], hit=hits[key];
        if(hit===t||hit===marker){ok=false;break}
        hits[key]=marker;
      }
      if(!ok)continue;
      ++stat.goodAppends;
      stat.lengths[w]=(stat.lengths[w]??0)+1;
      const prior=stat.profiles[D];
      if(prior===undefined||prior.span>w){
        stat.profiles[D]={anchorSpan:D,span:w,support:ss.concat([w])};
      }
    }
  }
 }
 return [accept,stat];
}
function finish(state){
 const p=Object.values(state.profiles).sort((a,b)=>a.anchorSpan-b.anchorSpan), pareto=[];
 let v=215;
 for(const q of p)if(q.span<v){pareto.push(q);v=q.span}
 return {exact7:state.exact7,passesK4:state.passesK4,replayKeys:state.replayKeys,
 goodAppends:state.goodAppends,hist:state.hist,lengths:state.lengths,profiles:p,pareto};
}

const [accept,stat]=stateFor(214);
for(let lo=3;lo<=68;lo+=5){
  const hi=Math.min(68,lo+4),p=probe7(136,4,accept,lo,hi);
  console.error(JSON.stringify({lo,hi,ms:p.ms,tri:p.tri,K4:p.nc,exact7:stat.exact7,meanKeys:stat.replayKeys}));
}
const r=finish(stat);
if(r.passesK4!==5395829 || r.exact7!==1154524 || r.replayKeys!==999652640 || r.goodAppends!==0)
  throw Error("Unexpected incremental tabulation");
console.log(JSON.stringify(r,null,2));
