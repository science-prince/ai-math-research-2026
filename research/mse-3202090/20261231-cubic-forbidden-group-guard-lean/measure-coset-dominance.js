"use strict";
const periods=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,6983776800];
const gcd=(a,b)=>b===0?a:gcd(b,a%b);
const prime=n=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>1;};
const mods=Array.from({length:4996},(_,i)=>i+5).filter(l=>prime(l)&&periods.some(D=>D%(l-1)===0));
function pow(a,e,l){let y=1;while(e){if(e%2)y=y*a%l;a=a*a%l;e=Math.floor(e/2);}return y;}
function factors(n){const z=[];for(let d=2;d*d<=n;d++)if(n%d===0){z.push(d);while(n%d===0)n/=d;}if(n>1)z.push(n);return z;}
function phaseResidues(D){return Array.from({length:D},(_,e)=>e).filter(e=>e%6===2||e%6===4);}
function utf8len(s){return encodeURIComponent(s).replace(/%[0-9A-Fa-f]{2}/g,"_").length;}
const Ds=[120,360];
const Ns=Ds.map(D=>phaseResidues(D));
const result=[];
for(const ell of mods) {
 const fac=factors(ell-1), image=new Uint8Array(ell);
 for(let a=0;a<ell;a++)image[((a*a%ell*a%ell)-a+ell)%ell]=1;
 const tables=Ds.map(()=>new Map());
 for(let lane=0;lane<ell;lane++){
   const q=(25+24*lane)%ell;if(!q)continue;
   let order=ell-1;
   for(const p of fac)while(order%p===0&&pow(q,order/p,ell)===1)order/=p;
   for(let i=0;i<Ds.length;i++){
     const d=gcd(Ds[i],order), h=order/d;if(h>3)continue;
     const phases=[...new Set(Ns[i].map(e=>e%d))];
     const step=pow(q,d,ell);
     if(pow(step,h,ell)!==1)throw Error("period mismatch");
     for(const e0 of phases){
       const targets=[];let v=pow(q,e0,ell),valid=true;
       for(let j=0;j<h;j++){
         const y=(v+ell-q)%ell;if(image[y]){valid=false;break;}
         targets.push(y);v=v*step%ell;
       }
       if(valid){const claim=[lane,d,e0,h];tables[i].set(claim.join(","),{claim,targets});}
     }
   }
 }
 const combined=new Map(tables.flatMap(t=>[...t]));
 const byLane=new Map();
 const survivors=[];
 let droppedLiftChecks=0;
 for(const item of [...combined.values()].sort((a,b)=>a.claim[1]-b.claim[1])) {
   const [lane,d,e0,h]=item.claim;
   if(!byLane.has(lane))byLane.set(lane,[]);
   const earlier=byLane.get(lane);
   if(earlier.some(({claim:[_,dd,ee]})=>d%dd===0&&e0%dd===ee)){
     droppedLiftChecks+=h;
   } else {
     earlier.push(item);survivors.push(item);
   }
 }
 for(const {claim:[lane,d,e0]} of combined.values())
   if(!byLane.get(lane).some(({claim:[_,dd,ee]})=>d%dd===0&&e0%dd===ee))
     throw Error("lost a projected phase");
 const summarize=(entries)=>{
   const marks=new Set(entries.flatMap(e=>e.targets));
   for(const x of marks)if(image[x])throw Error("cubic image overlap");
   let list="["+[...marks].sort((a,b)=>a-b).join(",")+"]";
   let word=0n;for(const x of marks)word|=1n<<BigInt(x);
   const hex="0x"+word.toString(16);
   const c="["+entries.map(o=>"⟨"+o.claim.join(",")+"⟩").join(",")+"]";
   const raw="⟨"+ell+","+list+","+c+"⟩";
   const alt="⟨"+ell+","+(hex.length<list.length?hex:list)+","+c+"⟩";
   const groups=new Map();
   for(const {claim:[lane,d,residue,h]} of entries){
     const id=[lane,d,h].join(",");
     if(!groups.has(id))groups.set(id,[lane,d,h,[]]);
     groups.get(id)[3].push(residue);
   }
   const dense=[],singles=[],normalized=[];
   for(const [lane,d,h,es0] of groups.values()){
      const es=es0.slice().sort((a,b)=>a-b);
      if(es.some((v,i)=>i>0&&es[i-1]===v))throw Error("duplicate grouped residue");
      for(const e of es)normalized.push([lane,d,e,h].join(","));
      const numeric=es.reduce((m,e)=>m|(1n<<BigInt(e)),0n);
      const rs="["+es.join(",")+"]",hx="0x"+numeric.toString(16);
      dense.push("⟨"+[lane,d,h,rs].join(",")+"⟩");
      singles.push("⟨"+[lane,d,h,hx.length<rs.length?hx:rs].join(",")+"⟩");
   }
   const sorted=entries.map(o=>o.claim.join(",")).sort();
   if(sorted.join(";")!==normalized.sort().join(";"))throw Error("packed roundtrip mismatch");
   let groupedRaw="⟨"+ell+","+list+",["+dense.join(",")+"]⟩";
   const groupedHypo="⟨"+ell+","+(hex.length<list.length?hex:list)+",["+singles.join(",")+"]⟩";
   return {claims:entries.length,liftChecks:entries.reduce((a,o)=>a+o.targets.length,0),marks:marks.size,
           claimBytes:utf8len(c),sparseListBytes:list.length,hybridMarksBytes:Math.min(list.length,hex.length),
           rawBytes:utf8len(raw),hypotheticalHybridBytes:utf8len(alt),groups:groups.size,
           groupedRawBytes:utf8len(groupedRaw),hypotheticalGroupedHybridBytes:utf8len(groupedHypo),
           listMembershipWorstCase:ell*marks.size};
 };
 result.push({ell,s120:summarize([...tables[0].values()]),s360:summarize([...tables[1].values()]),merged:summarize([...combined.values()]),retained:summarize(survivors),droppedLiftChecks});
}
const sum=k=>Object.fromEntries(Object.keys(result[0][k]).map(f=>[f,result.reduce((a,r)=>a+r[k][f],0)]));
const out={periods:mods.length,sumModuli:mods.reduce((a,b)=>a+b,0),s120:sum("s120"),s360:sum("s360"),merged:sum("merged"),retained:sum("retained"),largestMergedMarkSet:result.reduce((a,b)=>a.merged.marks>=b.merged.marks?a:b),eligiblePeriodRecords:result.filter(r=>r.merged.claims>0).length,result};
if(out.s120.claims!==19366||out.s120.liftChecks!==24456)throw Error("archived coarse catalogue mismatch: "+JSON.stringify(out.s120));
console.log(JSON.stringify(out));
