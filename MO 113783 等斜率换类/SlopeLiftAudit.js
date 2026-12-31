// Exact BigInt audit of the finite-scale lift, using independent respected partitions.
const ck=(q,s)=>{if(!q)throw Error(s)};
const gd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const x=a%b;a=b;b=x}return a};
const lc=(a,b)=>a/gd(a,b)*b;
const md=(a,m)=>(a%m+m)%m;
function R(a,b){let g=gd(a,b);return [a/g,b/g]}
const mul=(u,v)=>R(u[0]*v[0],u[1]*v[1]), key=u=>u[0]+"/"+u[1];
const forward=([r,m,s,n],x)=>{
 if(md(x-r,m)===0n)return [s+n*((x-r)/m),R(n,m)];
 if(md(x-s,n)===0n)return [r+m*((x-s)/n),R(m,n)];
 return [x,[1n,1n]];
};
const isolate=([r,m],[s,n])=>md(r-s,gd(m,n))!==0n;
const canonical=(a,b)=>a+":"+b;
let seed=113783;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)}
function makeTree(r,m,d,all,atoms){
 const v={r,m,shape:"*"};all.push(v);
 if(d<4&&m<72n&&(d===0||rand(7)>d)){
   const b=BigInt(2+rand(2)),sub=[];
   for(let j=0n;j<b;j++)sub.push(makeTree(r+j*m,b*m,d+1,all,atoms));
   v.shape=b+"("+sub.map(x=>x.shape).join(",")+")";
 }else atoms.push([r,m]);
 return v;
}
const res={families:0,withUnequalModuli:0,withCoarsePiece:0,maxModulus:0,atomCases:0,pointOrbits:0,encodedVertices:0,nonUnitPointOrbits:0,checkedIncidences:0,checkedNontrivialIncidences:0,maxDistinctScales:0,maxOrbit:0,maxLiftGenerators:0,uncheckedCandidateFamilies:0};

function align(g){
 for(const b of [2n,3n,4n,5n,6n]){
   const d=[],models=[];
   for(const [r,m,s,n] of g){
     let a=m,c=n;while(a%b===0n)a/=b;while(c%b===0n)c/=b;
     if(a!==c)break;d.push(a);models.push([m/a,n/a]);
   }
   if(d.length!==g.length)continue;
   const P=d.reduce((a,b)=>lc(a,b),1n),fine=[];
   for(let i=0;i<g.length;i++){
     const [r,m,s,n]=g[i],c=P/d[i],part=[];
     for(let j=0n;j<c;j++)part.push([r+j*m,c*m,s+j*n,c*n]);
     ck(part.every(([a,p,z,q])=>p===P*models[i][0]&&q===P*models[i][1]&&0n<=a&&a<p&&0n<=z&&z<q&&isolate([a,p],[z,q])),"bad common-base refinement");
     fine.push(part)
   }
   return {b,P,fine,diverse:new Set(d).size>1};
 }
 return null;
}

function audit(atoms,g){
 const aligned=align(g);
 if(aligned){res.alignedFamilies=(res.alignedFamilies||0)+1;if(aligned.diverse)res.diverseCofactors=(res.diverseCofactors||0)+1;res.maxRefinedGenerators=Math.max(res.maxRefinedGenerators||0,aligned.fine.reduce((s,v)=>s+v.length,0));}
 const index=new Map(atoms.map(([r,m],i)=>[canonical(r,m),i]));
 const cert=g.map(([r,m,s,n])=>atoms.map(([x,d],i)=>{
   const ab=md(x-r,m)===0n&&d%m===0n,ba=md(x-s,n)===0n&&d%n===0n;
   const ha=!isolate([x,d],[r,m]),hb=!isolate([x,d],[s,n]);
   ck(ab===ha&&ba===hb&&!(ab&&ba),"partition atom crosses a generator boundary");
   let y=x,f=d;
   if(ab){y=s+n*((x-r)/m);f=n*(d/m)}
   if(ba){y=r+m*((x-s)/n);f=m*(d/n)}
   const j=index.get(canonical(y,f));ck(j!==undefined,"missing whole image atom");return j;
 }));
 for(const pi of cert)ck(new Set(pi).size===atoms.length&&pi.every((v,i)=>pi[v]===i),"not an atom involution");
 res.families++;res.atomCases+=atoms.length;
 if(g.some(([r,m,s,n])=>m!==n))res.withUnequalModuli++;
 if(cert.some(p=>p.filter((v,i)=>v!==i).length>2))res.withCoarsePiece++;
 res.maxModulus=Math.max(res.maxModulus,...atoms.map(v=>Number(v[1])));
 const glob=new Set();
 for(let start=0;start<atoms.length;start++)if(!glob.has(start)){
   const torbit=[start];glob.add(start);
   for(let j=0;j<torbit.length;j++)for(const p of cert){
     const v=p[torbit[j]];if(!glob.has(v)){glob.add(v);torbit.push(v)}
   }
   for(const k of [-3n,0n,4n]){
     const points=torbit.map(i=>[atoms[i][0]+k*atoms[i][1],atoms[i][1]]),
           first=points[0][0],t0=points[0][1];
     const todo=[first],scales=new Map([[first,[1n,1n]]]);
     for(let j=0;j<todo.length;j++){
       const x=todo[j];
       for(const f of g){const [y,a]=forward(f,x), u=mul(scales.get(x),a);
         if(!scales.has(y)){scales.set(y,u);todo.push(y)}
         else ck(key(scales.get(y))===key(u),"path-dependent scale");
       }
     }
     ck(scales.size===points.length&&points.every(([x,t])=>key(scales.get(x))===key(R(t,t0))),"direct orbit/scale does not match atom certificate");
     const vals=Array.from(new Map([...scales.values()].map(u=>[key(u),u])).values()),H=BigInt(vals.length);
     const tags=new Map(vals.map((u,i)=>[key(u),BigInt(i)])),C=vals.reduce((z,u)=>lc(z,u[0]),1n);
     const factor=u=>{ck((C*u[1])%u[0]===0n,"nonintegral scale");return (C*u[1])/u[0]};
     const enc=(x,u)=>H*factor(u)*x+tags.get(key(u));
     const lifts=[];
     for(let i=0;i<g.length;i++){
       const [r,m,s,n]=g[i],ratio=R(n,m);
       for(const u of vals){
         const v=mul(u,ratio);if(!tags.has(key(v)))continue;
         const p=H*factor(u)*m, pp=H*factor(v)*n, a=enc(r,u),b=enc(s,v);
         ck(p===pp&&a!==b&&0n<=a&&a<p&&0n<=b&&b<p,"invalid exact equal-modulus lift");
         lifts.push([i,[a,p,b,p]]);
       }
     }
     ck(lifts.length<=g.length*vals.length,"too many lift colors");
     res.maxLiftGenerators=Math.max(res.maxLiftGenerators,lifts.length);
     if(aligned)for(const [x,t] of points)for(let i=0;i<g.length;i++){
       const y=forward(g[i],x)[0],possible=aligned.fine[i].map(F=>forward(F,x)[0]).filter(v=>v!==x);
       ck(possible.length===+(x!==y)&&(x===y||possible[0]===y)&&scales.has(y),"split product or original orbit preservation failed");
       res.refinementIncidences=(res.refinementIncidences||0)+1;
     }
     const encPoints=new Map(points.map(([x,t])=>[enc(x,scales.get(x)),x]));
     ck(encPoints.size===points.length,"encoding collision");
     const active=new Map();
     for(const [z,x] of encPoints){
       const img=[];
       for(let j=0;j<g.length;j++){
         const [y,u]=forward(g[j],x),s=enc(y,scales.get(y));
         const actual=lifts.filter(([i,v])=>i===j&&forward(v,z)[0]!==z).map(([i,v])=>forward(v,z)[0]);
         ck(actual.length===+(x!==y)&&(x===y||actual[0]===s),"extra or missing labelled lift edge");
         if(x!==y){img.push(s);res.checkedNontrivialIncidences++}res.checkedIncidences++;
       }
       active.set(z,img);
     }
     const z0=enc(first,[1n,1n]),got=new Set([z0]),zl=[z0];
     for(let j=0;j<zl.length;j++)for(const z of active.get(zl[j]))if(!got.has(z)){got.add(z);zl.push(z)}
     ck(got.size===encPoints.size&&zl.every(z=>encPoints.has(z)),"encoded connected component differs");
     res.pointOrbits++;res.encodedVertices+=points.length;
     if(vals.length>1)res.nonUnitPointOrbits++;
     res.maxDistinctScales=Math.max(res.maxDistinctScales,vals.length);res.maxOrbit=Math.max(res.maxOrbit,points.length);
   }
 }
}
function run(){
 const P=[[0n,3n],[1n,6n],[4n,6n],[2n,9n],[5n,9n],[8n,9n]];
 audit(P,[[0n,3n,1n,6n],[1n,6n,4n,6n],[2n,9n,5n,9n]]);
 // Nontrivial crossing + distinct cofactors: choose one arm with 2-adic splitting, one with cofactor 3.
 const bridge=[[0n,6n],[2n,6n],[4n,6n],[1n,12n],[5n,12n],[9n,12n],[3n,4n]];
 audit(bridge,[[0n,2n,1n,4n],[0n,6n,5n,12n],[1n,12n,2n,6n]]);
 const P2=[[0n,4n],[2n,8n],[6n,8n],[1n,6n],[3n,6n],[5n,12n],[11n,12n]];
 audit(P2,[[0n,4n,2n,8n],[1n,6n,5n,12n],[5n,12n,11n,12n]]);

 for(let it=0;it<360;it++){
   const all=[],atoms=[];makeTree(0n,1n,0,all,atoms);const pairs=[];
   for(let a=0;a<all.length;a++)for(let b=a+1;b<all.length;b++){
     const x=all[a],y=all[b];
     if(x.shape===y.shape&&isolate([x.r,x.m],[y.r,y.m]))pairs.push([x.r,x.m,y.r,y.m])
   }
   const count=3+rand(6),g=[];ck(pairs.length>0,"sample without transpositions");
   for(let j=0;j<count;j++)g.push(pairs[rand(pairs.length)]);
   audit(atoms,g);
 }
 // Direct exact illustration of the obstruction: adjacency on a fixed 2-3 exponent slice.
 for(let e=0;e<=24;e++){
   const s=Array.from({length:e+1},(_,j)=>(2n**BigInt(j))*(3n**BigInt(e-j))), S=new Set(s);
   const seen=new Set([s[0]]),todo=[s[0]];
   for(let j=0;j<todo.length;j++){
     const x=todo[j],v=[];
     if(x%2n===0n)v.push(3n*(x/2n));
     if(x%3n===0n)v.push(2n*(x/3n));
     for(const y of v){ck(S.has(y),"wrong fixed exponent sum");if(!seen.has(y)){seen.add(y);todo.push(y)}}
   }
   ck(seen.size===e+1,"wrong obstruction component size");
 }
 return {...res,obstructionExponentCases:25};
}

console.log(JSON.stringify(run(),null,2));
