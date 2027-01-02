"use strict";
// Independent fixed-point/outward exponential and BigInt rational audit.
function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a;}
function rat(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n)return rat(-a,-b);const g=gcd(a,b);return [a/g,b/g];}
const q=(s)=>{s=String(s);if(!s.includes("."))return rat(s);const ds=s.split(".")[1].length;return rat(s.replace(".",""),10n**BigInt(ds));};
const A=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const M=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
const D=(a,b)=>rat(a[0]*b[1],a[1]*b[0]);
const S=(a,b)=>A(a,[-b[0],b[1]]);
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const p=(a,n)=>rat(a[0]**BigInt(n),a[1]**BigInt(n));
const norm=(a)=>a[0]+"/"+a[1];
const chk=(name,a,b)=>{if(!lt(a,b))throw Error(name+": "+norm(a)+" !< "+norm(b));console.log("OK",name);};
const SCALE=10n**50n;
const ceil=(a,b)=>(a+b-1n)/b;
function expI(x){
  if(x[0]<0n||!lt(x,q(73)))throw Error("Taylor range");
  const u=x[0]*SCALE/x[1], v=ceil(x[0]*SCALE,x[1]);
  let xl=SCALE,xh=SCALE, low=SCALE,high=SCALE;
  for(let i=1n;i<=72n;i++){
    xl=xl*u/(SCALE*i);xh=ceil(xh*v,SCALE*i);
    low+=xl;high+=xh;
  }
  return [rat(low,SCALE),rat(high+ceil(xh*v,73n*SCALE-v),SCALE)];
}
const lower=(x)=>expI(x)[0], upper=(x)=>expI(x)[1];
const t=q(750),x=q("6.62"),m=q(13300),k=q(11100),L=q(6);
const rho=q("12.9"),mu=q(".515"),c=q("7.906"),r=q("6.625"),s=q(".114555"),g=q(".1689");
const one=q(1),two=q(2),three=q(3),five=q(5),ell=q("3.005"),w=q("1.000002"),u=q("1.000001");
const rP=A(r,D(one,x)),sP=A(s,D(L,m)),Q=D(M(M(rP,sP),c),L),a=q("7.902"),logrho=q("2.557");
chk("log(t)",upper(x),t);
chk("nonreal modulus",one,M(w,S(one,D(one,p(t,2)))));
chk("real modulus",A(one,D(one,M(three,p(t,2)))),u);
chk("log series zone",D(w,t),D(one,q(749)));
chk("ell",D(M(three,w),S(one,D(one,q(749)))),ell);
chk("complex lambda term",D(M(three,u),S(one,D(u,p(t,13)))),q(4));
chk("real lambda term",two,p(t,15));
chk("lambda small",D(five,p(t,13)),q(".001"));
chk("U not 1",five,q(14));
chk("log gamma",upper(q("17.78")),D(p(t,3),q(8)));
chk("m lower endpoint",m,D(M(S(M(three,q("17.78")),q(".001")),t),ell));
chk("rank",D(L,c),M(r,s));
chk("capacity lower",one,Q);
chk("capacity",Q,p(M(L,g),2));
chk("R ceiling",rP,q(7));
chk("S ceiling",sP,one);
chk("K lower endpoint",k,D(M(m,x),c));
chk("N/mx",A(D(L,c),D(L,M(m,x))),one);
chk("selected-grid delta",A(S(Q,one),D(M(two,M(sP,c)),M(L,x))),q(".08"));
chk("k multiplicity",D(one,M(q(4),S(k,one))),q(".00003"));
let gain=q(0);
for(let i=2;i<20;i++){
  const v=S(D(q(i),q(20)),q(".08"));
  gain=A(gain,D(S(p(v,2),q(".00003")),q(i+1)));
}
chk("weighted product gain",q(".315"),gain);
chk("mu low",rat(1,3),mu);
chk("mu high",mu,one);
chk("a upper",rho,lower(D(a,M(mu,L))));
chk("logrho lower",upper(logrho),rho);
chk("a/c gap",D(q("6.7"),m),S(one,D(a,c)));
chk("5G1",D(M(M(M(five,g),L),q(7)),two),q(20));
chk("log20",q(20),lower(three));
chk("log m0",m,lower(q(10)));
chk("log m slope",q(10),M(q("1.52"),x));
chk("log x lower domain",x,lower(two));
chk("log x derivative",q(4),x);
chk("bivariate y error",A(A(a,three),M(A(S(two,q("6.7")),q("1.52")),x)),q(0));
chk("log k",k,lower(q("9.4")));
chk("factorial monotonic startup",A(q("9.4"),q(".5")),M(q(".001"),k));
chk("b upper",M(D(c,two),A(r,D(sP,x))),lower(S(q("4.77"),q("1.501"))));
chk("ln N0",M(L,k),lower(q("11.2")));
chk("normalized small terms",A(D(M(two,q("11.2")),k),D(two,M(L,p(k,2)))),q(".0021"));
const rl=D(M(rho,ell),t);
chk("arch and denominator",M(M(M(g,L),c),A(M(rP,rl),M(sP,A(q(4),D(rl,x))))),q("6.5"));
const sig=S(one,D(p(S(one,mu),2),two)),lhs=M(S(M(sig,L),one),logrho);
const rhs=A(S(A(q(".0021"),q("4.77")),q(".315")),q("6.5"));
chk("global strict gap",rhs,lhs);
console.log("SIGMA",norm(sig),"LHS",norm(lhs),"RHS",norm(rhs),"GAIN",norm(gain));
console.log("EXACT CUBE CAP",p(t,3)[0].toString());
