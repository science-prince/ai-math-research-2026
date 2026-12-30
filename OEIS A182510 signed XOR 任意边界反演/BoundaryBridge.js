// Independent BigInt two's-complement and Euclidean quotient checker.
const crypto=require('crypto'),digest=x=>crypto.createHash('sha256').update(JSON.stringify(x)).digest('hex');
const mod=(a,m)=>((a%m)+m)%m, div=(a,m)=>(a-mod(a,m))/m;
const REF=new Map([[0,0n],[1,1n]]);
function ref(j){return REF.get(j);}
for(let j=2;j<=36;j++)REF.set(j,(ref(j-1)^BigInt(j))-ref(j-2));
for(let j=-1;j>=-13;j--)REF.set(j,(ref(j+1)^BigInt(j+2))-ref(j+2));
function physical(M,N,X,Y){
 let B=M*N,a=new Map([[0,M*X],[1,1n+M*Y]]);
 for(let j=2;j<=36;j++)a.set(j,(a.get(j-1)^(B+BigInt(j)))-a.get(j-2));
 for(let j=-1;j>=-13;j--)a.set(j,(a.get(j+1)^(B+BigInt(j+2)))-a.get(j+2));
 return a;
}
function quotient(M,N,X,Y){
 // Use sign-normalized positive/negative mask split (not Python's direct q^tau formula).
 const w=new Map([[0,X],[1,Y]]);
 function f(z,j){
  let s=ref(j)<0n;
  if(BigInt(j+1)>=0n)return s?-((-z)^N):(z^N);
  const n=N-1n;
  return s?(-1n-((-z)^n)):((z^n)+1n);
 }
 for(let j=2;j<=36;j++)w.set(j,f(w.get(j-1),j-1)-w.get(j-2));
 for(let j=-1;j>=-13;j--)w.set(j,f(w.get(j+1),j+1)-w.get(j+2));
 return w;
}
function closedMinus(N,Y){
 if(!(N&1n))throw Error('odd mask');
 if(Y%2n===0n)return 0n;
 const p=(N-1n)/2n,y=(Y-1n)/2n,T=(N^p)-y;
 if(T===0n)return 2n*N;
 let z=T,r=0n;while(!(z&1n)){z>>=1n;r++;}
 const q=mod(p,1n<<r),b=(p>>r)&1n;
 return 2n*(1n+2n*q-b*(1n<<(r+1n)));
}
function root(M,N,Y,j){
 let x=0n,L=1n;while(L<=N){L*=2n;x-=quotient(M,N,x,Y).get(j);}
 x-=quotient(M,N,x,Y).get(j);
 if(quotient(M,N,x,Y).get(j)!==0n)throw Error('fixed point');
 return x;
}
function rec(M,N,X,Y){
 const a=physical(M,N,X,Y),w=quotient(M,N,X,Y);
 for(let j=-13;j<=36;j++){
  if(a.get(j)!==ref(j)+M*w.get(j))throw Error('split');
 }
 if((a.get(-2)===0n)!==(Y===0n))throw Error('phase1');
 if((a.get(-13)===0n)!==(a.get(-1)===0n)||(a.get(-1)===0n)!==(a.get(2)===3n)||(a.get(2)===3n)!==(X===(Y^N)))throw Error('phase2');
 const abs=x=>x<0n?-x:x;
 if(abs(w.get(36)-X)>24n*N||abs(w.get(-12)-X)>8n*N)throw Error('bound');
 let L=1n;while(L<=N)L*=2n;
 const rx=mod(X,L),ry=mod(Y,L),low=quotient(M,N,rx,ry);
 for(let j of [-12,0,36]){
  if(w.get(j)!==low.get(j)+X-rx||(a.get(j)===0n)!==(X===rx-low.get(j)))throw Error('root');
 }
 const rh=[-12,0,36].map(j=>root(M,N,Y,j));
 for(let [i,j] of [-12,0,36].entries())if((a.get(j)===0n)!==(X===rh[i]))throw Error('fixed equivalence');
 if(abs(rh[0])>8n*N||abs(rh[2])>24n*N)throw Error('fixed bound');
 const v=(abs(X)+abs(Y)+N)%16n,sh=1n<<v,ch=quotient(M,N,X+sh,Y-3n*sh);
 for(let j of [-12,0,36])if(mod((X+sh-ch.get(j))-(X-w.get(j)),2n*sh)!==0n)throw Error('contraction');
 if(N&1n){
  const V=(X^N)-Y,U=(V^N)-X;
  if((a.get(-12)===0n)!==(w.get(-3)===0n)||(w.get(-3)===0n)!==(X===(V^N)-((V-1n)^(N-1n))))throw Error('short inverse');
  if(rh[0]!==closedMinus(N,Y))throw Error('closed negative');
  if((rh[0]===0n)!==(Y%2n===0n))throw Error('negative parity');
  if(Y%2n!==0n&&(mod(rh[0],4n)!==2n||abs(rh[0])>2n*N))throw Error('negative root');
  if(mod(rh[2],8n)!==4n)throw Error('positive valuation');
 }
 return [Number(M),Number(N),String(X),String(Y),[-13,-12,-2,-1,0,1,2,36].map(j=>String(a.get(j))),[-12,0,36].map(j=>String(rx-low.get(j))),rh.map(String)];
}
const s=Date.now(),rows=[];
for(let M of [128n,256n,1024n])for(let u=1n;u<=16n;u++)for(let X=-10n;X<=10n;X++)for(let Y=-10n;Y<=10n;Y++) rows.push(rec(M,3n*u,X,Y));
for(let i=1n;i<=1500n;i++){
 const M=1n<<(7n+i%12n),N=3n*(i*7919n%(1n<<27n)+1n),X=(i*1000000000037n%(1n<<59n))*(i&1n?-1n:1n),Y=(i*i*1000000000000037n%(1n<<60n))*(i&2n?-1n:1n);
 rows.push(rec(M,N,X,Y),rec(M,N,Y^N,Y),rec(M,N,X,0n));
}
const table=[];
for(let N of [1n,3n,5n,7n])for(let Y=0n;Y<8n;Y++){
 const roots=[];
 for(let X=0n;X<8n;X++)if(mod(quotient(256n,N,X,Y).get(36),8n)===0n)roots.push(Number(X));
 if(roots.length!==1||roots[0]!==4)throw Error('mod8');
 table.push([Number(N),Number(Y),4]);
}
console.log('MOD8',table.length,'allRoot4','sha',digest(table));
console.log('SYNTHETIC',rows.length,'sha',digest(rows),'elapsedMs',Date.now()-s,'EXIT_OK');
// Genuine complete sequence in BigInt (no fixed-width truncation).
const p0=new Set([0,36,1179684,1966068,1966080,2359332,3375360,3538980,4161792,5505012,5505024,5898228,5898240,6291444]),p1=new Set([983038,1572862,2555902,3145726]),p2=new Set([49139,380915,933875,1413107,1622003,3145715]);
const LIMIT=3*2**22,targets=[];
for(let n=3145729;n<=LIMIT;n++){
 let r=n%6291456,s=n%3145728;
 if(p0.has(r)){let j=n%768;if(j===756)j=-12;targets.push([n,0,n-j,j]);}
 else if(p1.has(s))targets.push([n,1,n+2,-2]);
 else if(p2.has(s))targets.push([n,2,n+13,-13]);
}
let needed=new Set(targets.flatMap(([n,_,B,j])=>[n,B,B+1])),hi=Math.max(...needed),vals=new Map(),zeros=[0],a=0n,b=1n;
for(let n=2;n<=hi;n++){
 let c=(b^BigInt(n))-a;a=b;b=c;
 if(needed.has(n))vals.set(n,b);
 if(b===0n)zeros.push(n);
}
const actual=[];
for(let [n,phase,B,j] of targets){
 let BB=BigInt(B),M=BB&(-BB),N=BB/M,X=div(vals.get(B),M),Y=div(vals.get(B+1)-1n,M),w=quotient(M,N,X,Y);
 if(vals.get(n)!==ref(j)+M*w.get(j)||vals.get(n)===0n)throw Error('actual');
 if(phase===0){
  let rho=root(M,N,Y,j);
  if((vals.get(n)===0n)!==(X===rho))throw Error('actual inverse');
  if(j===-12&&(rho!==closedMinus(N,Y)||(rho===0n)!==(Y%2n===0n)||(rho<0n?-rho:rho)>2n*N))throw Error('actual short');
  if(j===36&&mod(rho,8n)!==4n)throw Error('actual valuation');
 } else if(phase===1){if((vals.get(n)===0n)!==(Y===0n))throw Error('actual p1');}
 else if((vals.get(n)===0n)!==(X===(Y^N)))throw Error('actual p2');

 actual.push([n,phase,B,j,Number(M),String(X),String(Y),String(vals.get(n))]);
}
console.log('GENUINE',actual.length,'phaseCounts',[0,1,2].map(p=>actual.filter(x=>x[1]===p).length),'zeros',JSON.stringify(zeros),'sha',digest(actual),'EXIT_OK');
for(let row of actual)console.log('ACTUAL',JSON.stringify(row));
