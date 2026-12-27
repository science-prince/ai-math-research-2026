
function pairs(a){
 const out=[[0,0]];
 for(const a0 of a){const l=out.length;for(let j=0;j<l;j++){const [s,k]=out[j];out.push([s+a0,k+1]);}}
 return out
}
function prepare(a,K){
 const S=K===4?12:60,P=pairs(a);
 const ksum=Array(K+1).fill(0n);
 for(const [s,k] of P){if(k>K)continue;const m=1n<<BigInt(s);if(ksum[k]&m)return null;ksum[k]|=m}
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

function core6(limit){
 const low=31, MAX=118, offset=120, results=[];
 const reflect=(l,s)=>l.map(i=>s-i).reverse();
 for(let s=low;s<=limit;s++){
   let count=0, anchor=0, kept=0, source=0, left=0, right=0, pairsTried=0, failsJoint=0, supports=[], leftSupports=[], jointSupports=[];
   for(let v=4;v<s;v++)for(let a=1;a<Math.min(v-2,s-v);a++){
      ++anchor;
      const base=prepare([0,a,v,s],4);
      if(!base)continue;
      const [m,B]=base,J=[];
      for(let x=a+1;x<v;x++){const u=B(1,x);if(u&&!(u&m))J.push([x,u]);}
      for(let i=0;i<J.length;i++)for(let j=i+1;j<J.length;j++){
        const [x,u]=J[i],[y,t]=J[j];if(u&t)continue;const q=B(2,x+y);
        if(!q||q&(m|u|t))continue;
        count++;let list=[0,a,x,y,v,s];
        for(const seed of [list,reflect(list,s)]){
          source++;const [ms,F]=prepare(seed.map(i=>i+offset),4);
          for(let b=Math.max(1,63-s);2*b+1<=MAX-s;b++){
            const lb=F(1,offset-b);if(!lb||lb&ms)continue;left++;leftSupports.push({b,seed});
            for(let h=b+1;b+s+h<=MAX;h++){
              pairsTried++;
              const rb=F(1,offset+s+h);
              if(!rb||rb&(ms|lb))continue;right++;jointSupports.push([0,...seed.map(x=>x+b),s+h+b]);
              const ab=F(2,2*offset+s+h-b);
              if(!ab||ab&(ms|lb|rb)){failsJoint++;continue;}
              supports.push([0,...seed.map(x=>x+b),s+h+b]);
              kept++;
            }
          }
        }
      }
   }
   results.push({s,anchor,count,source,left,pairsTried,right,failsJoint,kept,supports,leftSupports,jointSupports})
 }
 return results;
}

function verifyCrossProduct(sites){
 let points=[{v:0,k:0,inds:[]}], seen=new Map();
 for(const [i,val] of sites.entries()){
  const fixed=points.length;
  for(let j=0;j<fixed;j++){
   const {v,k,inds}=points[j];if(k>=4)continue;
   const p={v:v+val,k:k+1,inds:inds.concat(i)},q=p.v*(12/p.k);
   if(seen.has(q)){
     const r=seen.get(q);
     if(p.v*r.k!==r.v*p.k)throw Error("bad cross-product");
     return [p.inds,r.inds,p.v,r.v];
   }
   seen.set(q,p); points.push(p);
  }
 }
 return null;
}
function replay(core){
 let n=0, joint=[], weakRight=0;
 const MAX=118;
 for(const g of core){
   if(g.leftSupports.length!==g.left||g.jointSupports.length!==g.right)throw Error("counts");
   for(const {b,seed} of g.leftSupports){
     if(verifyCrossProduct([0,...seed.map(t=>t+b)]))throw Error("left list not legal");
     for(let h=b+1;b+g.s+h<=MAX;h++){
       n++;
       const short=verifyCrossProduct([0,...seed.map(t=>t+b),b+g.s+h]);
       if(!short)throw Error("not ruled out");
     }
   }
   for(const a of g.jointSupports){
     const hit=verifyCrossProduct(a);
     if(!hit)throw Error("bad purported joint survivor");
     if(!hit.slice(0,2).some(u=>u.includes(0)&&u.includes(7)))throw Error("joint means not isolated");
     if(verifyCrossProduct(a.slice(0,7))||verifyCrossProduct(a.slice(1)))throw Error("proper survivor mismatch");
     joint.push([a,...hit]);weakRight++;
   }
 }
 if(n!==core.reduce((a,r)=>a+r.pairsTried,0)||weakRight!==core.reduce((a,r)=>a+r.right,0))throw Error("mismatch");
 return {independentPairReplay:n, independentJointReplay:weakRight, joint};
}
function anchorCount(min,max){
 let c=0;
 for(let s=min;s<=max;s++)for(let b=Math.max(1,63-s);2*b+1<=118-s;b++)
   for(let h=b+1;b+s+h<=118;h++)c++;
 return c;
}

const all=core6(60); const verification=replay(all);
console.log(JSON.stringify({core:all,H2_anchors:anchorCount(31,60),...verification}));
