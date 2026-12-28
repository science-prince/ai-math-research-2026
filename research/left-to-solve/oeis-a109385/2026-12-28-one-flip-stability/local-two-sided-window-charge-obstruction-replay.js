"use strict";
function pop(x){let t=0;for(;x;x&=x-1)t++;return t;}
function C(n,k){if(k<0||k>n)return 0n;k=Math.min(k,n-k);let x=1n;for(let i=1;i<=k;i++)x=x*BigInt(n-i+1)/BigInt(i);return x;}
function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}
for(let w=2;w<=10;w++){
 const holes=[(1<<Math.floor(w/2))-1,((1<<w)-1)^((1<<Math.floor(w/2))-1)];
 const Q=3**w, trueFace=new Uint8Array(Q), parent=[], ones=[],zeros=[];
 for(let q=0;q<Q;q++){
  let a=0,b=0,u=q;const p=[];
  for(let i=0;i<w;i++){
   const s=u%3;u=Math.floor(u/3);
   if(s===0)a|=1<<i;if(s===1)b|=1<<i;
   if(s!==2)p.push(q+(2-s)*3**i);
  }
  parent.push(p);ones.push(pop(b));zeros.push(pop(a));
  trueFace[q]=+(!holes.some(h=>(h&a)===0&&(h&b)===b));
 }
 let pure=0,mix=0,num=0n,den=1n;
 for(let t=0;t<Q;t++)if(trueFace[t]&&!parent[t].some(y=>trueFace[y])){
  const l=ones[t],s=zeros[t];
  if(l+s!==2)throw Error("unexpected codimension");
  if(l===1)mix++;else pure++;
  const d=C(w+l,l)*C(w+s,s), nn=num*d+den, dd=den*d, g=gcd(nn,dd);
  num=nn/g;den=dd/g;
 }
 const i=Math.floor(w/2),j=Math.ceil(w/2);
 if(pure!==2*i*j||mix!==i*(i-1)+j*(j-1))throw Error("unexpected face counts");
 if(w===8&&(num!==136n||den!==135n))throw Error("expected exact codimension-and-weight check failed");
 console.log("WIDTH",w,"FACES_ENUMERATED",Q,"SAME_SIGN",pure,"OPPOSITE_SIGN",mix,"WEIGHT",num.toString()+"/"+den.toString());
}
