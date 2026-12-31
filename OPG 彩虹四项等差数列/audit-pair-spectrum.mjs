// Node >=18. Finite exact identities + separately computed numerical spectrum sanity audits.
"use strict";
const ck=(a,b)=>{if(!a)throw Error(b);};
const seq=n=>Array.from({length:n},(_,i)=>i);
const WIN=[[0,1,2,3],[1,2,3,4],[2,3,4,5],[3,4,5,6],[0,2,4,6]];
const FOREST=[[0,4,1],[1,5,1],[2,6,1],[0,2,-1],[1,3,-1]];
const count=x=>{let n=0;while(x){n++;x&=x-1;}return n;};
const wdeg=seq(7).map(j=>WIN.filter(w=>w.includes(j)).length);
ck(String(wdeg)==="2,2,4,4,4,2,2","all five incidences even");
const walsh=new Map(),degree={};
for(let S=0;S<32;S++){
 let m=0,z=1;
 for(let i=0;i<5;i++)if(S>>i&1){const [a,b,sgn]=FOREST[i];m^=(1<<a)|(1<<b);z*=sgn;}
 ck(!walsh.has(m),"forest edge-parity map injective");
 walsh.set(m,z);const d=count(m);degree[d]=(degree[d]||0)+1;
}
ck(JSON.stringify(degree)==='{"0":1,"2":9,"4":19,"6":3}',"exact even degrees");
const d1=[...walsh].slice(1).reduce((a,[u])=>a+count(u)-1,0);
const d2=[...walsh].slice(1).reduce((a,[u])=>a+7-count(u),0);
ck(d1===81&&d2===105,"exact Weil/error degree totals");
const good=[];let signChecks=0;
for(let mask=0;mask<128;mask++){
 const a=seq(7).map(i=>mask>>i&1);
 let pred=WIN.every(w=>w.reduce((s,i)=>s+a[i],0)===2);
 if(pred)good.push(a.join(""));
 const edge=FOREST.every(([i,j,z])=>(1-2*a[i])*(1-2*a[j])===z);
 const sum=[...walsh].reduce((s,[u,z])=>s+z*((count(u&mask)&1)?-1:1),0);
 ck(pred===edge&&sum===32*Number(pred),"equivalence of windows, forest, and Walsh identity");
 if(pred)for(let signs=0;signs<128;signs++){
   let D=0,R=0,prod=1;
   for(const S of WIN){
    const u=S.filter(i=>a[i]===0),v=S.filter(i=>a[i]===1);
    const c=(signs>>u[0]&1)===(signs>>u[1]&1),d=(signs>>v[0]&1)===(signs>>v[1]&1);
    if(c&&d)D++;if(!c&&!d)R++;prod*=c===d?1:-1;
   }
   ck(D+R>0&&prod===1,"every assigned sign vector has a good window");
   signChecks++;
 }
}
ck(good.sort().join(",")==="0011001,0110011,1001100,1100110","four explicit two-type patterns");
const root=563n,squared=root*root;
ck(squared===316969n&&squared-561n*root-1072n===54n&&(squared-1n)*54n>3840n,"index two threshold");
ck(656100n**2n===430467210000n,"general subgroup threshold square");

const pat4=seq(16).filter(j=>count(j)===2);
function mods(p){return q=>((q%p)+p)%p;}
function expTable(p){
 const n=p-1,mod=mods(p);
 for(let g=2;g<p;g++){
   const E=new Int16Array(p).fill(-1);let x=1,i=0;
   for(;E[x]===-1;i++,x=mod(x*g))E[x]=i;
   if(i===n)return E;
 }
 throw Error("primitive generator expected");
}
function data(p,m,rescale){
 const E=expTable(p), f=seq(p).map(x=>x?Number((E[x]*rescale+1)%m>=Math.floor(m/2)):0),s=new Int8Array(p),c=new Uint8Array(p);
 for(let t=0;t<2;t++){
   const a=seq(p-1).map(x=>x+1).filter(x=>f[x]===t).sort((x,y)=>((x*x+5*x+11)%p)-((y*y+5*y+11)%p)||x-y);
   for(let i=0;i<a.length;i++){const x=a[i];s[x]=i%2?-1:1;c[x]=2*t+Number(s[x]<0);}
 }
 return {E,f,s,c};
}
function audit(p,m,k){
 const mod=mods(p),{E,f,s,c}=data(p,m,k);
 const masks=new Map(pat4.map(j=>[j,[0,0]])), covers=new Uint8Array(p*p);
 let T=0,Tmode=0,D=0,R=0,split=0,maxMultiplicity=0,spectralChecks=0;
 function vals(a,r,len){return seq(len).map(j=>mod(a+r*j));}
 for(let a=0;a<p;a++)for(let r=1;r<p;r++){
   const V=vals(a,r,4);if(V.includes(0))continue;
   const j=V.reduce((m,v,i)=>m|(f[v]<<i),0);
   if(!masks.has(j))continue;
   const X=V.filter(v=>!f[v]),Y=V.filter(v=>f[v]),u=s[X[0]]*s[X[1]],v=s[Y[0]]*s[Y[1]];
   masks.get(j)[0]+=u;masks.get(j)[1]+=v;split++;
   if(u===1&&v===1)D++;if(u===-1&&v===-1)R++;
   ck((u===-1&&v===-1)===(new Set(V.map(v=>c[v])).size===4),"genuinely rainbow");
 }
 for(let a=0;a<p;a++)for(let r=1;r<p;r++){
   const V=vals(a,r,7);if(V.includes(0))continue;
   const word=V.map(x=>f[x]).join("");
   if(!good.includes(word))continue;
   T++;Tmode+=Number(word==="0011001");
   let cert=0;
   for(let j=0;j<5;j++){
     const Q=WIN[j].map(i=>V[i]),step=j===4?mod(2*r):r,sta=Q[0];
     const fP=Q.filter(x=>!f[x]),fQ=Q.filter(x=>f[x]);
     ck(fP.length===2&&fQ.length===2,"both merged types twice");
     ck(step!==0&&String(vals(sta,step,4))===String(Q),"window counting map");
     const n=++covers[sta*p+step];maxMultiplicity=Math.max(maxMultiplicity,n);
     if(s[fP[0]]*s[fP[1]]===s[fQ[0]]*s[fQ[1]])cert++;
   }
   ck(cert>0,"four-chair circuit survives actual coloring");
 }
 const E2=[...masks.values()].flat().reduce((a,b)=>a+b,0);
 ck(E2===2*(D-R)&&T<=5*(D+R)&&maxMultiplicity<=5,"oriented counts");
 let maxSpec=0;
 const phi=p-1,C=seq(phi).map(i=>Math.cos(2*Math.PI*i/phi)),S=seq(phi).map(i=>Math.sin(2*Math.PI*i/phi));
 for(const [mask,target] of masks)for(let typ=0;typ<2;typ++){
   const P=seq(4).filter(j=>(mask>>j&1)===typ),Q=seq(4).filter(j=>(mask>>j&1)!==typ);
   const i=P[0],j=P[1];let inv=1;while(mod(inv*(j-i))!==1)inv++;
   const a=Q.map(k=>mod((j-k)*inv)),b=Q.map(k=>mod((k-i)*inv));
   const roots=Q.map((_,l)=>seq(p).find(t=>mod(a[l]+b[l]*t)===0));
   ck(roots.every(t=>t!==0&&t!==1)&&roots[0]!==roots[1],"all multiplicative sum roots distinct");
   let ratio=0;
   const Kernels=Array.from({length:m},()=>null);
   for(let x=1;x<p;x++)if(f[x]===typ){
     const ct=E[x]%m;
     let K=Kernels[ct];
     if(!K){
       K=[];
       for(let t=1;t<p;t++)if(t!==1){
         const [u,v]=a.map((a,l)=>mod(x*(a+b[l]*t)));
         if(u&&v&&f[u]!==typ&&f[v]!==typ)K.push(t);
       }
       Kernels[ct]=K;
       for(let h=1;h<phi;h++){
         let c=0,s=0;
         for(const t of K){const z=(h*E[t])%phi;c+=C[z];s+=S[z];}
         const amp=Math.hypot(c,s);
         ck(amp<=(m===2?Math.sqrt(p)+2:4*m*Math.sqrt(p))+1e-7,"spectrum compatible with explicit bound");
         maxSpec=Math.max(maxSpec,amp);spectralChecks++;
       }
     }
     for(const t of K){const y=mod(x*t);if(f[y]===typ)ratio+=s[x]*s[y];}
   }
   ck(ratio===target[typ],"exact ratio reformulation of quadratic correlation");
 }
 let legendreRaw=null;
 if(m===2){
   let scaled=0;
   for(let t=0;t<p;t++){
     const keys=seq(7).map(i=>mod(t+i));if(keys.includes(0))continue;
     for(const [m,z] of walsh){let a=z;
       for(let j=0;j<7;j++)if(m>>j&1&&E[keys[j]]%2)a=-a;
       scaled+=a;
     }
   }
   ck(T*32===phi*scaled,"exact index-two seven count by Walsh expansion");
   legendreRaw=scaled;
 }
 return {p,m,T,Tmode,D,R,split,E2,maxMultiplicity,spectralChecks,maxSpec,legendreRaw};
}
const tests=[];
for(const p of [11,13,17,19,23,31,37,43,47,73,97,109,127,193,257]){
 for (const m of [2,3,4,5,6,8])if((p-1)%m===0)tests.push(audit(p,m,1));
}
function reflection(p){
 const mod=mods(p), q=Math.floor(p/4),pairs=seq((p-1)/2).map(i=>i+1),c=new Int8Array(p);
 const A=pairs.slice().sort((x,y)=>((x*x+3*x+7)%p)-((y*y+3*y+7)%p)||x-y);
 for(let i=0;i<A.length;i++){
   const u=A[i],label=2*Number(i>=q)+Number(i%2===0);
   c[u]=label;c[p-u]=label^1;
 }
 const sizes=seq(4).map(i=>Array.from(c).filter(x=>x===i).length);
 ck(sizes.every(x=>x===q||x===q+1),"near-equilibrium incl center");
 let tests=0,by2=0,by3=0;
 const pair=x=>c[mod(x)]>>1;
 const isR=a=>new Set(a.map(x=>c[mod(x)])).size===4;
 for(let x=1;x<p;x++){
   if(pair(x)!==pair(3*x)){ck(isR([-3*x,-x,x,3*x]),"symmetric witness");by3++;}
   if(pair(x)!==pair(0)&&pair(2*x)===pair(0)){
     ck(Number(isR([-x,0,x,2*x]))+Number(isR([x,0,-x,-2*x]))===1,"one of two centered witnesses");by2++;
   }
   tests++;
 }
 const H=new Set([1]), q1=[1];
 for(let i=0;i<q1.length;i++)for(const a of [-1,2,3]){
   const z=mod(q1[i]*a);if(!H.has(z)){H.add(z);q1.push(z);}
 }
 const pairNonzero=sizes[0]+sizes[1]-1;
 if(!by2&&!by3)ck(pairNonzero%H.size===0&&(p-1-pairNonzero)%H.size===0,"no gadget implies orbit divisibility");
 if(p%24!==1)ck(by2+by3>0,"restricted congruence theorem on this instance");
 return {p,sizes,tests,by2,by3,H:H.size};
}
const ref=[5,7,11,13,17,19,23,31,37,43,73,97,109].map(reflection);
console.log("circuit and constants",JSON.stringify({good,degree,d1,d2,signChecks,q:String(root),p:String(squared),generalThresholdSquare:String(656100n**2n)}));
console.log("exact counts / numerical kernel verification",JSON.stringify(tests));
console.log("reflection",JSON.stringify(ref));
console.log("audit totals",JSON.stringify({colorings:tests.length,AP4Split:tests.reduce((a,x)=>a+x.split,0),AP7Special:tests.reduce((a,x)=>a+x.T,0),kernelModes:tests.reduce((a,x)=>a+x.spectralChecks,0),reflections:ref.length}));
