"use strict";
const assert=require("node:assert/strict"),crypto=require("node:crypto"),mod=(x,n)=>(x%n+n)%n;
const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;},bit=(x,i)=>!!(x>>i&1);
function gcd(a,b){return b?gcd(b,a%b):a}function lcm(a,b){return a/gcd(a,b)*b}
function crossings(f,D){let n=0;for(let x=-D;x<0;x++)if(f(x)>=0)n++;return n;}
function auditRows(fs,m,P,caps,evenCount=fs.length){
 for(let i=0;i<evenCount;i++)assert.equal(crossings(fs[i],caps[i])%2,0);
 for(let x=0;x<P;x++){
  let lower=new Set(Array.from({length:2*m-1},(_,i)=>x-m+1+i));
  for(let i=0;i<fs.length;i++){
   let f=fs[i],y=f(x);assert.equal(f(y),x);assert.equal(f(x+P),y+P);
   assert(!lower.has(y));assert(Math.abs(x-y)<=caps[i]);
   if(y>x)for(let z=x-caps[i];z<y;z++)if(!lower.has(z))assert(f(z)<x,JSON.stringify({x,i,z,y,m}));
   lower.add(y);
  }
 }
}
function census(m){
 const S=m+2,s=S/2,d=S-1,L=S+1,P=2*S,num=1<<S;
 let count=0,oddClean=0,evenReferenceOdd=0,byX={},hash=crypto.createHash("sha256");
 for(let A=1;A<num;A++)if(pop(A)%2){
  let ok=true;for(let j=0;j<s;j++)if(bit(A,j)&&bit(A,j+s)){ok=false;break;}if(!ok)continue;
  const lab=x=>Math.floor(mod(x,P)/2),on=x=>bit(A,lab(x)),F=x=>x+(x%2===0?-d:d),
        H3=x=>2*x-F(x),H4=x=>on(x)?x+S:on(x-S)?x-S:F(x),
        N=x=>on(x)?F(x):x+S,R=x=>on(x-S)?F(x):x-S,
        H1=x=>x+(mod(x,2*m)<m?m:-m),H2=x=>2*x-H1(x);
  let path=Array.from({length:P},()=>null),pnum=0,activePath=new Map;
  for(let j=0;j<S;j++)if(bit(A,j)){
    let a=pnum++;activePath.set(j,a);
    for(let t of [0,1]){path[2*j+t]=[a,1];path[2*mod(j+s,S)+t]=[a,0];}
  }
  for(let j=0;j<s;j++)if(!bit(A,j)&&!bit(A,j+s))for(let t of [0,1]){
    let a=pnum++;path[2*j+t]=[a,1];path[2*(j+s)+t]=[a,0];
  }
  for(let X=A;;X=(X-1)&A){
   for(let B=0;B<(1<<pnum);B++){
    let forced=true;for(let [j,p] of activePath)if(bit(X,j)&&!bit(B,p))forced=false;if(!forced)continue;
    const G=x=>{let [i,c]=path[mod(x,P)];return bit(B,i)===!!c?N(x):R(x)},
          E=x=>x%2===0&&bit(X,lab(x)),H5=x=>E(x)?x+L:E(x-L)?x-L:G(x);
    if(crossings(H5,L)%2)continue;
    count++;let size=pop(X),grp=byX[size]??={models:0,oddClean:0,evenReferenceOdd:0};grp.models++;
    const M=x=>E(x)?x-d:x+L,Rm=x=>E(x-L)?x+d:x-L,
      M0=x=>{let j=lab(x);if(bit(A,j)||bit(A,mod(j+s,S))){
        let a=bit(A,j)?j:mod(j+s,S),i=activePath.get(a);
        return bit(B,i)?(bit(A,j)?x-S:x+S):F(x);
      }else return 2*x-G(x);};
    // Directly check residual coverage via all 8 exterior signed slots.
    for(let x=0;x<P;x++){
      const used=new Set([H1(x),H2(x),H3(x),H4(x),H5(x)]);
      const rest=[-L,-S,-d,-m,m,d,S,L].map(g=>x+g).filter(y=>!used.has(y)).sort((a,b)=>a-b);
      assert.deepEqual(rest,[M0(x),M(x),Rm(x)].sort((a,b)=>a-b));
      assert.equal(M0(M0(x)),x);assert.equal(M(Rm(x)),x);assert(M(M(x))>x);
    }
    let fs=[H1,H2,H3,H4,H5,M0],caps=[m,m,d,S,L,S],Q=lcm(2*m,P);
    auditRows(fs,m,Q,caps,5);
    assert.equal(crossings(M0,S)%2,1-size%2);
    // Compute actual M path winding from one residue cycle, independent of proof's mean count.
    let x=0,h=new Int32Array(P),seen=new Set();for(let n=0;n<P;n++){let r=mod(x,P);assert(!seen.has(r));seen.add(r);h[r]=Math.floor(x/P);x=M(x);}
    let K=x/P;assert.equal(K,L-size);assert(Number.isInteger(K));
    const mlab=x=>mod(Math.floor(x/P)-h[mod(x,P)],K);
    for(let x=0;x<P;x++)assert.equal(mlab(x),mlab(M(x)));
    if(size%2){
      let ref=x=>x%2===0?M(x):Rm(x);
      let flip=crossings(ref,L)%2===1;
      let H7=x=>(x%2===0)!==(flip&&mlab(x)===0)?M(x):Rm(x),H8=x=>H7(x)===M(x)?Rm(x):M(x);
      let QQ=lcm(2*m,P*K);auditRows([...fs,H7,H8],m,QQ,[...caps,L,L],8);
      oddClean++;grp.oddClean++;
    }else{evenReferenceOdd++;grp.evenReferenceOdd++;}
    hash.update(JSON.stringify([A,X,B,K,crossings(M0,S)])+"\n");
   }
   if(X===0)break;
  }
 }
 return {m,count,oddClean,evenReferenceOdd,byX,digest:hash.digest("hex")};
}
console.log(JSON.stringify(census(4)));
