const QX=1000,S=1e6,cacheAngle=new Map();
const denY=1000000n*1000000000n, piU=3141592654n;
const fac=Array.from({length:23},(_,i)=>i===0?1n:0n);
for(let i=1;i<fac.length;i++)fac[i]=fac[i-1]*BigInt(i);
const cons=Array.from({length:12},(_,i)=>((i&1)?-1n:1n)*(fac[22]/fac[2*i])*(denY**BigInt(22-2*i)));
function fineAngle(x,y){
 if(Math.abs(x-y)>=2*QX)return 0;
 if(x+y<=2*QX)return S;
 if(x>y)[x,y]=[y,x];
 const key=x*6001+y;
 if(cacheAngle.has(key))return cacheAngle.get(key);
 const minFac=BigInt(x*x+y*y-4*QX*QX)*fac[22]*denY**22n, mul=BigInt(2*x*y);
 let t=Math.max(0,Math.floor(Math.acos((x*x+y*y-4*QX*QX)/(2*x*y))*S/Math.PI)-1);
 t=Math.min(t, S-1);
 if(!Number.isSafeInteger(t)||t<0||BigInt(t)*piU>=3141592653n*BigInt(S)){
   throw Error("invalid finite Taylor argument");
 }
 while(t>0){
    const z=(BigInt(t)*piU)**2n;
    let p=0n;
    for(let j=11;j>=0;j--)p=p*z+cons[j];
    if(mul*p>=minFac)break;
    t--;
 }
 cacheAngle.set(key,t);
 return t;
}

const h=+process.argv[2]||5,l=+process.argv[3]||1700,d=128188,C=2*S-14*d,D=3523;
let min=1e10,locus=[];
for(let x=l;x<D;x+=h)for(let y=x;y<D;y+=h){
 const xH=Math.min(x+h,D),yH=Math.min(y+h,D);
 const t=Math.min(fineAngle(x,yH),fineAngle(Math.min(xH,yH),yH))+fineAngle(x,5000)+fineAngle(y,5000);
 if(t<min){min=t;locus=[x,y,xH,yH];}
}
if(min<=C||5*fineAngle(l,l)<=2*S||fineAngle(5000,5000)<d-1)throw Error("marker proof did not close");
console.log({h,l,C,min,locus,passed:true,angleQueries:cacheAngle.size});

