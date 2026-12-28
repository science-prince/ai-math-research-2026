'use strict';
const mod=process.argv[2]||'12';
const top=Number(mod);
const C=(n,k)=>{let v=1;for(let j=1;j<=k;j++)v=v*(n-j+1)/j;return Math.round(v)};
function syms(n){
  let best=[0], all=[[0]];
  for(let hi=0;hi<=n;hi++){
    let v=best[hi], patterns=all[hi].slice();
    for(let lo=0;lo<=hi;lo++){
      const old=Math.max(0,lo-1), w=C(n,lo)*C(n-lo,hi-lo), p=w+best[old];
      if(p>=v){
        if(p>v){patterns=[];v=p}
        const block=((2**(hi-lo+1))-1)<<lo;
        for(const x of all[old])patterns.push(x|block);
      }
    }
    best.push(v);all.push(patterns);
  }
  return [best[n+1],all[n+1]]
}
function counts(n,profile){
  const nv=2**n, nf=3**n;
  const pow3=Array.from({length:n},(_,i)=>3**i);
  const F=new Uint16Array(nf), T=new Uint8Array(nf), P=new Uint8Array(nf);
  const global=new Uint8Array(nv), bits=new Uint8Array(nv);
  let count=0;
  for(let x=1;x<nv;x++) bits[x]=bits[x>>1]+(x&1);
  const cubes=new Map();
  function containing(x){
    if (cubes.has(x)) return cubes.get(x);
    const list=new Int32Array(nv); 
    for(let i=0;i<n;i++){
      const add=pow3[i]*(((x>>i)&1)+1);
      for(let j=0;j<1<<i;j++)list[j+(1<<i)]=list[j]+add;
    }
    cubes.set(x,list);return list;
  }
  function child(k, fn){
    let v=k;
    for(let i=0;i<n;i++){
      if(v%3===0){const p=pow3[i];fn(k+p);fn(k+2*p)}
      v=(v/3)|0;
    }
  }
  for(let x=0;x<nv;x++){
    global[x]=(profile>>bits[x])&1;
    if(!global[x])for(const k of containing(x)) F[k]++;
  }
  for(let k=0;k<nf;k++)if(!F[k]){T[k]=1;child(k,j=>P[j]++)}
  for(let k=0;k<nf;k++)if(T[k]&&!P[k])count++;
  
  const start=count, outcomes=[0,0], deltas=Array(4).fill(-Infinity);
  let doubleAdd=0,singleAdd=0;
  const yes=i=>i>=0&&i<=n&&((profile>>i)&1);
  function run(k,s){let r=0;while(yes(k+s)){k+=s;r++;}return r;}
  function single(k){
    const a=run(k,-1),b=run(k,1);
    return a+b===0?1:(a>0?C(k,a)*(1-a):0)+(b>0?C(n-k,b)*(1-b):0);
  }
  function joint(x,y){
    const k=bits[x],l=bits[y], d=l-k, a=run(k,-1),b=run(k,1);
    let correction=0;
    if(d===0&&bits[x^y]===2){
      if(a>0)correction+=C(k-1,a-1);
      if(b>0)correction+=C(n-k-1,b-1);
      if(a>0&&b>0)correction+=1-2*(a===1)-2*(b===1);
    } else if(d>0&&(x&y)===x&&b===d-1){
      if(d===1)correction=1-(a===0)-(run(l,1)===0);
      else correction=1-2*d+d*(d-1);
    }
    return single(k)+single(l)+correction;
  }

  let witness=null, tested=0, ties=0, singleTies=0;
  const maximal=new Set();
  function flip(x){
    if(global[x]){
      for(const k of containing(x))if(F[k]++===0){
        T[k]=0;if(!P[k])count--;
        child(k,j=>{if(--P[j]===0 && T[j])count++})
      }
    }else{
      for(const k of containing(x))if(--F[k]===0){
        T[k]=1;if(!P[k])count++;
        child(k,j=>{if(P[j]++===0 && T[j])count--})
      }
    }
    global[x]^=1;
  }
  for(let i=0;i<=n;i++){
    const x=(1<<i)-1;
    const was=global[x];flip(x);if(!was){if(count-start!==single(i))throw Error(JSON.stringify([n,profile,'single formula',i,count-start,single(i)]));singleAdd++;}
    if(count===start)singleTies++;
    flip(x);
  }
  for(let a=0;a<=n;a++)
    for(let b=0;b<n-a;b++)
      for(let c=b;c<=n-a-b;c++){
        if(b+c===0) continue;
        const x=(1<<(a+b))-1,
          y=((1<<a)-1)|(((1<<c)-1)<<(a+b));
        const t=2*global[x]+global[y];
        if(x===y)throw Error("same");
        flip(x);flip(y);
        if(count-start>deltas[t]){deltas[t]=count-start;witness=[a,b,c,t,count]}
        if(t===0){const expected=joint(x,y);if(count-start!==expected)throw Error(JSON.stringify([n,profile,'joint formula',a,b,c,count-start,expected]));doubleAdd++;}
        if(count===start){ties++;maximal.add([a+b,a+c,a].join(','));}
        tested++;
        flip(y);flip(x);
        if(count!==start)throw Error(JSON.stringify([n,profile,'undo',x,y,count,start]))
      }
  return {singleAdd,doubleAdd,start,tested,ties,singleTies,deltas,maximal:[...maximal]};
}

for(let n=2;n<=top;n++){
  let A=0,B=0;
  for(let p=0;p<1<<(n+1);p++){
    const r=counts(n,p);
    A+=r.singleAdd;B+=r.doubleAdd;
  }
  console.log(JSON.stringify({n,allSymmetricProfiles:(1<<(n+1)),singleAdd:A,doubleAdd:B}));
}
