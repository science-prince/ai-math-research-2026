'use strict';
const crypto=require('node:crypto');
function bin(n,k){let v=1;for(let i=1;i<=k;i++)v=v*(n-i+1)/i;return Math.round(v);}
function tables(n){
  const nv=1<<n, nf=3**n;
  const pc=new Uint8Array(nv);for(let i=1;i<nv;i++)pc[i]=pc[i>>1]+(i&1);
  const p3=Array.from({length:n},(_,i)=>3**i);
  const faces=[];
  for(let k=0;k<nf;k++){
    let a=0,b=0,z=0,v=k,p=[];
    for(let i=0;i<n;i++,v=(v/3)|0){
      const d=v%3;
      if(d!==0)p.push(k-d*p3[i]);
      if(d===0||d===2)b|=1<<i;
      if(d===2)a|=1<<i;
    }
    for(let s=b;;s=(s-1)&b){
      if((s&a)===a)z=(z|(1<<s))>>>0;
      if(s===0)break;
    }
    faces.push([pc[b],z,p]);
  }
  return {pc,faces};
}
function primeCounts(n,faceRows,mask){
  const m=new Uint8Array(n+1);
  for(const [r,v,p] of faceRows){
    if(((v&mask)>>>0)!==v)continue;
    if(!p.some(i=>((faceRows[i][1]&mask)>>>0)===faceRows[i][1]))m[r]++;
  }
  return m;
}
function pop(x){x>>>=0;let s=0;while(x){x=(x&(x-1))>>>0;s++;}return s;}
function incl(x,y){return ((x&y)>>>0)===(x>>>0);}
function ups(n){let v=[0,1];for(let k=1;k<=n;k++){
 const sh=1<<(k-1),u=[];
 for(const a of v)for(const b of v)if(incl(a,b))u.push((a|(b<<sh))>>>0);
 v=u;
}
return v;
}
function faceData(b,u){
 const nv=1<<b, full=nv===32?0xffffffff:((1<<nv)-1);
 let forced=0,min=0;
 for(let x=0;x<nv;x++){
  const on=(u>>>x)&1;
  let ok=true;
  for(let i=0;i<b;i++){
   if(on&&((x>>i)&1)&&((u>>>(x^(1<<i)))&1)){ok=false;break;}
   if(!on&&!((x>>i)&1)&&!((u>>>(x|(1<<i)))&1)){ok=false;break;}
  }
  if(ok){if(on)min++;else forced|=1<<x;}
 }
 return [min,((~(u|forced))&full)>>>0];
}

const b=5, lim=32, maxGlobal=243, want=10, minR=2;
const Ns=[9,10,11,12], stats=Ns.map(n=>({n,prunedGlobal:0,prunedPattern:0,queued:0,tables:0,checked:0,fail:null}));
const U=ups(b), {faces,pc}=tables(b);
const full=0xffffffff;
const emb=[];
for(let e=1;e<31;e++){
 const r=pc[e];if(r<minR)continue;
 const pos=[];for(let i=0;i<b;i++)if((e>>>i)&1)pos.push(i);
 const map=[];
 for(let i=0;i<1<<r;i++){let z=0;for(let j=0;j<r;j++)if((i>>>j)&1)z|=1<<pos[j];map.push(z);}
 emb.push({r, map});
}
const co=[];
for(let r=0;r<b;r++){
 const cs=[];
 for(let a=0;a<1<<r;a++){let s=0;for(let w=0;w<1<<r;w++)if((a&w)===a)s|=1<<w;cs.push(s>>>0);}
 co.push(cs);
}
const memo=new Map();
function optUpper(r,must,allow){
 const id=String(r)+':'+String(must)+':'+String(allow);
 if(memo.has(id))return memo.get(id);
 const f=allow^must;
 let best=0;
 for(let u=f;;u=(u-1)&f){
  const mask=must|u;
  let p=0;
  for(let a=0;a<1<<r;a++){
   const req=co[r][a];
   if(((must>>>a)&1)||((mask&req)>>>0)!==req)continue;
   let good=true;
   for(let i=0;i<r;i++)if((a>>>i)&1){
    const h=co[r][a^(1<<i)];
    if(((mask&h)>>>0)===h){good=false;break;}
   }
   if(good)p++;
  }
  best=Math.max(best,p);
  if(!u)break;
 }
 memo.set(id,best);
 return best;
}
const scales=Ns.map(n=>{
 let scale=1;for(let r=minR;r<b;r++)scale*=bin(n-r,b-r);
 return {scale,weights:Array.from({length:b},(_,r)=>r>=minR?scale/bin(n-r,b-r):0)};
});
const wsum=(m,i)=>{let x=0;for(let r=minR;r<b;r++)x+=m[r]*scales[i].weights[r];return x;};
const stages=[];
for(const u of U){
 const [a,op]=faceData(b,u), deficit=want-a, cases=2**pop(op);
 let ixs=[];
 for(let i=0;i<Ns.length;i++){
  if(maxGlobal-a<=(Ns[i]-b+1)*deficit)stats[i].prunedGlobal++;
  else ixs.push(i);
 }
 if(!ixs.length)continue;
 const up=[0,0,0,0,0], allowed=(op|u)>>>0;
 for(const {r,map} of emb){
  let must=0,poss=0;
  for(let i=0;i<map.length;i++){if((u>>>map[i])&1)must|=1<<i;if((allowed>>>map[i])&1)poss|=1<<i;}
  up[r]+=optUpper(r,must,poss);
 }
 ixs=ixs.filter(i=>{
  if(wsum(up,i)<=scales[i].scale*deficit){stats[i].prunedPattern++;return false;}
  stats[i].queued++;stats[i].tables+=cases;return true;
 });
 if(ixs.length) stages.push({u,a,ops:op,cases,ixs});
}
console.log(JSON.stringify({phase:'rigorous-plans',ups:U.length,memo:memo.size,stats}));
const fullLimit=1500000;
for(const p of stages.sort((x,y)=>x.cases-y.cases)){
 let remaining=p.ixs.filter(i=>stats[i].fail===null&&stats[i].checked<fullLimit);
 if(!remaining.length)continue;
 for(let s=p.ops;;s=((s-1)&p.ops)>>>0){
  const f=(p.u|s)>>>0,m=primeCounts(b,faces,f);
  if(m[b]!==p.a)throw Error('wrong anchor');
  for(const i of remaining){stats[i].checked++;if(wsum(m,i)>scales[i].scale*(want-p.a))stats[i].fail={f,u:p.u,m:[...m],scale:scales[i].scale,w:wsum(m,i)};}
  remaining=remaining.filter(i=>stats[i].fail===null&&stats[i].checked<fullLimit);
  if(!remaining.length || s===0)break;
 }
}
console.log(JSON.stringify({phase:'result',fullLimit,stats}));
