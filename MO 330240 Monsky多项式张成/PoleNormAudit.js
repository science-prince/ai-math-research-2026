/* Exact replay of local identities in the norm obstruction; Node.js >=18. */
"use strict";
const check=(ok,label)=>{if(!ok)throw new Error(label);};
const started=Date.now();
function bmul(x,y){
  let z=0n;while(y){if(y&1n)z^=x;x<<=1n;y>>=1n;}return z;
}
function at(p,q){
  let r=0n,x=1n;
  while(p){if(p&1n)r^=x;p>>=1n;x=bmul(x,q);}return r;
}
function ord(p){let j=0;while(p&&!(p&1n)){p>>=1n;j++;}return p?j:null;}
const f=0b1010n,g=0b1100n;
let orderChecks=0;
for(let t=2;t<512;t++){
  const h=BigInt(t),m=ord(h&~1n);
  check(ord(at(h,f)^(h&1n))===m,"f order");
  check(ord(at(h,g)^(h&1n))===2*m,"g order");orderChecks++;
}
function field(m,mod){
  const q=1<<m, elements=Array.from({length:q-1},(_,i)=>i+1);
  const mul=(a,b)=>{
    let z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&q)a^=mod;}return z;
  };
  const cube=x=>mul(mul(x,x),x), s3=Array.from({length:q},(_,i)=>cube(i)), iv=Array(q).fill(0);
  const lifts=Array.from({length:q},()=>[]), adj=Array.from({length:q},()=>[]);
  for(const x of elements){
    for(const y of elements)if(mul(x,y)===1){iv[x]=y;break;}
    check(iv[x],"field polynomial would be reducible");
    lifts[s3[x]].push(x);
  }
  for(const x of elements)for(const y of elements)if(s3[x^y]===mul(x,y))adj[x].push(y);
  // Use the parametrization only as an independent check of direct edges.
  for(const v of elements)if(v!==1){
    const fs=s3[v]^v, gs=s3[v]^mul(v,v);
    check(fs&&gs&&adj[fs].includes(gs),"base edge parameter");
  }
  let fullTriples=0, pairTests=0, normalized=0;
  for(const x of elements){
    const N=adj[x];
    for(let i=0;i<N.length;i++)for(let j=i+1;j<N.length;j++)for(const k of [-1,0,1]){
      const [s,t]=[N[i],N[j]], w=a=>(k<0?iv[a]:k===0?1:a);
      check(mul(x^s,w(s))!==mul(x^t,w(t)),"natural norm phase pair");
      pairTests++;
    }
    if(N.length!==3)continue;
    fullTriples++;
    check(N.reduce((p,s)=>mul(p,x^s),1)===mul(x,x),"F_x(x) product");
    for(const a of lifts[N[0]])for(const b of lifts[N[1]])for(const c of lifts[N[2]]){
      const A=[a,b,c], Z=A.map((h,i)=>mul(x^N[i],iv[h]));
      if((Z[0]^Z[1]^Z[2])!==0)continue;
      check(new Set(Z).size===3&&Z.every(z=>s3[z]===x),"triple check roots");
      check(Z.reduce(mul,1)===x&&A.reduce(mul,1)===x,"triple product");
      const x2=mul(x,x), x5=mul(mul(x2,x2),x);
      check(A.map(h=>mul(x2,iv[h])).reduce(mul,1)===x5,"norm cubic leading coefficient");
      normalized++;
    }
  }
  // This finite graph test is a cross-check only, not used to infer the
  // algebraic closure result proved by the polynomial argument.
  const done=new Set();let components=0;
  for(const x of elements){
    if(done.has(x))continue;
    const visited=[x];done.add(x);let allFull=true;
    for(let i=0;i<visited.length;i++){
      const a=visited[i];allFull&&=adj[a].length===3;
      for(const b of adj[a])if(!done.has(b)){done.add(b);visited.push(b);}
    }
    check(!allFull,"closed full component in finite audit");
    components++;
  }
  return {q,mod,components,fullTriples,pairTests,normalized};
}
const out={orderChecks,fields:[field(4,0x13),field(6,0x43),field(8,0x11b)],milliseconds:Date.now()-started};
globalThis.auditLine=JSON.stringify(out,null,2);
if(typeof console!=="undefined")console.log(globalThis.auditLine);
