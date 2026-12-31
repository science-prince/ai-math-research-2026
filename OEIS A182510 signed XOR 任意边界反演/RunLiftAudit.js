
const t0=Date.now(), a=new Map([[0,0n],[1,1n],[-1,0n],[-2,0n]]);
for(let i=2;i<=36;i++) a.set(i,(a.get(i-1)^BigInt(i))-a.get(i-2));
for(let j=-3;j>=-13;j--) a.set(j,(a.get(j+1)^BigInt(j+2))-a.get(j+2));
function calculate(j,N,X,Y){
 if(j===36){
  for(let i=2;i<=36;i++){
   const neg=a.get(i-1)<0n;
   const next=neg?1n+((Y-1n)^N)-X:(Y^N)-X;
   X=Y;Y=next;
  }
  return Y;
 }
 for(let p=-1;p>=-12;p--){
  const z=p+2;
  if(z>=0) Y=(X^N)-Y;
  else Y=a.get(z-1)<0n?((X-1n)^(N-1n))-Y:(X^(N-1n))+1n-Y;
  [X,Y]=[Y,X];
 }
 return X;
}
function exactLift(j,N,Y){
 const T=(N<0n?(-N):N)+1n;
 let bit=1n, x=0n;
 while(bit<=T){
  if(calculate(j,N,x,Y)&bit) x|=bit;
  bit*=2n;
 }
 const z=x-calculate(j,N,x,Y);
 if(calculate(j,N,z,Y)!==0n) throw new Error('integer terminal not zero');
 return z;
}
let mers=0,shift=0,slopes=0;
for(let t=3;t<=11;t++){
 const L=1n<<BigInt(t), N=L-1n;
 for(let Y=0n;Y<L;Y++){
  const expected=Y===L-5n?4n+4n*L:(Y===L-3n||Y===L-1n?4n-4n*L:4n);
  if(exactLift(36,N,Y)!==expected) throw new Error('Mersenne table');
  ++mers;
 }
}
for(const n of [32n,53n,64n,96n,256n,512n]){
 const L=1n<<n, N=L-1n;
 for(const Y of [-5n,-3n,-1n,0n,1n,L/2n,L-7n]){
  const expected=Y===-5n?4n+4n*L:(Y===-3n||Y===-1n?4n-4n*L:4n);
  if(exactLift(36,N,Y)!==expected) throw new Error('large Mersenne');
  ++mers;
 }
}
let seed=6757523953344323n;
function draw(n){
 seed=(6364136223846793005n*seed+1442695040888963407n)&((1n<<64n)-1n);
 return Number((seed>>29n)%BigInt(n));
}
for(let i=0;i<9000;i++){
 const j=i%2===0?36:-12;
 const r=draw(15)+(j===-12?1:0), s=1+draw(25);
 const L=1n<<BigInt(r), base=1n<<BigInt(s-1), whole=2n*base;
 const c=j===-12?BigInt(draw(Number(L/2n)))*2n+1n:BigInt(draw(Number(L)));
 const tail=draw(2)===0?0n:base-1n;
 const M=tail+BigInt(draw(511)-255)*base, MM=tail+BigInt(draw(511)-255)*base;
 const N=M*L+c, NN=MM*L+c;
 const X=BigInt(draw(10000000)-5000000), Y=BigInt(draw(10000000)-5000000);
 const XX=X+BigInt(draw(1000)-500)*L, YY=Y+BigInt(draw(1000)-500)*L;
 if((calculate(j,NN,XX,YY)-calculate(j,N,X,Y)-(XX-X))%(whole*L)) throw new Error('orbit lift');
 if(i<1500 && (exactLift(j,NN,YY)-exactLift(j,N,Y))%(whole*L)) throw new Error('root lift');
 shift++;
}
for(let k=1;k<=6;k++){
 const Q=1n<<BigInt(k);
 for(let m=-Q;m<Q;m++){
  for(const e of [-1n,1n]){
   let good=true;
   for(let z=0n;z<Q;z++) if(((z^m)-(e*z+m))%Q!==0n){good=false;break;}
   const tail=m&(Q/2n-1n);
   if(good!==(e===1n?tail===0n:tail===Q/2n-1n)) throw new Error('affine iff');
   slopes++;
  }
 }
}
console.log('INDEPENDENT_RUN_LIFT',slopes,shift,'ROOTS',1500,'MERSENNE',mers,'seconds',(Date.now()-t0)/1000);
