
const scale=1000000000000000n;
const bits=n=>n.toString(2).length, cl=n=>n<=1?0:bits(n-1);
function sieve(n){const b=new Uint8Array(n+1),P=[];for(let i=2;i<=n;i++)if(!b[i]){P.push(i);if(i*i<=n)for(let j=i*i;j<=n;j+=i)b[j]=1;}return[b,P]}
function pow(x,n,m){let y=1;for(;n;n=Math.floor(n/2),x=x*x%m)if(n%2)y=y*x%m;return y}
function powBig(x,n,m){let y=1n;for(;n;n>>=1n,x=x*x%m)if(n&1n)y=y*x%m;return y}
function valuations(p,q,l,j){let v=1,Q=BigInt(q), m=Q*Q,E=BigInt(l)**BigInt(j);while(powBig(BigInt(p),E,m)===1n){v++;m*=Q}return v}
function absRatio(q,v){const d=BigInt(q)**BigInt(v),a=BigInt(q);return [d*a-1n,d*(a-1n)]}
const multiply=([a,b],[c,d])=>[a*c,b*d];
function rRatio(p,a){const d=BigInt(p)**BigInt(Math.min(12,a+1));return [d+1n,d]}
function isHi([a,b]){return a>=2n*b}
function isLo([a,b], U, [c,d]){return U<scale && a*c*scale<=2n*b*d*(scale-U)}
function isTail([a,b], U, [c,d], [e,f]){const V=(scale-U)*f-scale*e;return V>0n&&a*c*scale*f<=2n*b*d*V}
function tail(l,J,B){const C=cl(l),b=cl(B),a=l-1;return [BigInt((1+b+C*(J+1))*a+C),2n*BigInt(l)**BigInt(J)*BigInt(a*a)]}
function qtables(Ps, Q, Q2, l,J,Bmax){
 const out=[];for(let j=1,L=l;j<=J;j++,L*=l){
  const lim=Math.floor((Bmax*(L-L/l)+cl(l))/(bits(Q)-1)), qlist=Ps.filter(q=>q>Q && q<=Q2 && (q-1)%(2*L)===0), tab=[0n];let h=0,z=1+2*L*(1+Math.floor((Q2-1)/(2*L)));
  while(tab.length<=lim){
    const q=h<qlist.length?qlist[h++]:(z+=2*L,z-2*L);
    tab.push(tab.at(-1)+(scale+BigInt(q-2))/BigInt(q-1));
  }
  out.push(tab);
 }
 return out;
}
function rootsTable(Ps, composite, P,Q,l,J){
 const ret=new Map();let edges=0;
 for(const q of Ps){
  if(q>Q)break;
  if((q-1)%(2*l)!==0)continue;
  let L=1,j=0;while(j<J&&(q-1)%(L*l)===0){L*=l;j++;}
  let g=2;while(pow(g,(q-1)/l,q)===1)g++;
  const step=pow(g,(q-1)/L,q);
  if(pow(step,L,q)!==1||pow(step,L/l,q)===1)throw Error('root order');
  for(let i=1,r=step;i<L;i++,r=r*step%q){let k=j,z=i;while(z%l===0){z/=l;k--}
    for(let p=r;p<=P;p+=q)if(p>=3&&!composite[p]){
      if(!ret.has(p))ret.set(p,[]);
      ret.get(p).push([q,k,valuations(p,q,l,k)]);edges++;
    }
  }
 }
 return [ret,edges];
}
function direct(p,Ps,Q,l,J){
 const out=[];
 for(const q of Ps){if(q>Q)break;if((q-1)%(2*l)!==0)continue;
  let z=p%q, orig=z;
  if(z===0||z===1)continue;
  for(let j=1,L=l;j<=J&&(q-1)%L===0;j++,L*=l){
    z=pow(z,l,q);
    if(z===1){out.push([q,j,valuations(p,q,l,j)]);break;}
  }
 }
 return out;
}
function v2(n){let e=0;for(;n%2===0;n/=2)e++;return e}
function rate(p,l,J,Q,tab, fac){
 const box=Array.from({length:J},()=>[1n,1n]);const even=Array(J).fill(0),ellvalu=Array(J).fill(0);for(const [q,j,v] of fac){box[j-1]=multiply(box[j-1],absRatio(q,v));if(v%2)even[j-1]+=v2(q+1)+v2(v+1)-1;for(let n=v+1;n%l===0;n/=l)ellvalu[j-1]++;}
 const B=bits(p),ram=p%l===1, Qlog=bits(Q)-1,un=[];
 let pref=[1n,1n], U=0n, reason='tail';
 let counts=[0,0,0,0,0,0];
 if(p===l)return {un,reason:'diagonal',counts};
 for(let j=1,L=l;j<=J;j++,L*=l){
   pref=multiply(pref,box[j-1]);
   U+=tab[j-1][Math.floor((B*(L-L/l)+cl(l))/Qlog)];
   const A=ram?multiply(pref,absRatio(l,j)):pref;
   const D=even.slice(0,j).reduce((a,b)=>a+b,0), C=ellvalu.slice(0,j).reduce((a,b)=>a+b,0);
   const required=L%4===1?1:v2(p+1)+v2(l+1)-1;
   const rm=ram&&j%2===1?v2(l+1)+v2(j+1)-1:0;
   let bad= D+rm>required || ((L%4===1||p%l!==l-1)&&C>0);
   if(isHi(A)){reason='lower-crossed-2';counts[1]++;break;}
   if(bad){counts[2]++;continue;}
   if(ram&&!bad){const a=BigInt((L-1)/2),P=BigInt(p),R=(BigInt(l)**BigInt(j+1)-1n)/BigInt(l-1)*(P-1n);
     bad=2n*powBig(P,a,R)*(powBig(P,a+1n,R)-1n)%R!==0n;
   }
   if(bad){counts[3]++;continue;}
   if(isLo(A,U,rRatio(p,(L-1)/2))){counts[0]++;}
   else un.push(j);
 }
 if(reason!=='lower-crossed-2'){
   const A=ram?multiply(pref,[BigInt(l),BigInt(l-1)]):pref;
   const D=even.reduce((a,b)=>a+b,0), C=ellvalu.reduce((a,b)=>a+b,0);
   const impossible= D>1 && (l%4===1 || D+(ram?v2(l+1):0)>v2(p+1)+v2(l+1)-1) || ((p%l!==l-1||l%4===1)&&C>0);
   if(impossible) reason='valuation-tail';
   else if(isTail(A,U,rRatio(p,(l**(J+1)-1)/2),tail(l,J,B))) reason='abundancy-tail';
   else un.push(0);
 }
 return {un,reason,counts};
}
function pass(P,Q,Q2,l,J,choose=null){const [mask,Ps]=sieve(Math.max(P,Q2));
 const tab=qtables(Ps,Q,Q2,l,J,bits(P)), roots=choose?null:rootsTable(Ps,mask,P,Q,l,J);
 const cs=[0,0,0,0,0,0],bucket={},un=[],edge=roots?roots[1]:0;
 let eb=edge; const q=choose||Ps.filter(p=>p>=3&&p<=P);
 for(const p of q){
   const fac=roots?roots[0].get(p)||[]:direct(p,Ps,Q,l,J);
   if(!roots)eb+=fac.length;
   const r=rate(p,l,J,Q,tab,fac); for(let i=0;i<cs.length;i++)cs[i]+=r.counts[i];
   if(r.un.length)un.push([p,r.un]);else bucket[r.reason]=(bucket[r.reason]||0)+1;
 }
 return {P,Q,Q2,l,J,n:q.length,edges:eb,counts:cs,bucket,un};
}
function residueScanTable(Ps, composite, P, Q, l, J){
 const ret=new Map();
 let edges=0, probes=0, powers=0, checks=0;
 for(const q of Ps){
  if(q>Q)break;
  if((q-1)%(2*l)!==0)continue;
  for(let t=2;t<q;t++){
   let z=t;probes++;
   for(let j=1,L=l;j<=J&&(q-1)%L===0;j++,L*=l){
    z=pow(z,l,q);powers++;
    if(z!==1)continue;
    for(let p=t;p<=P;p+=q)if(p>=3&&!composite[p]){
     const v=valuations(p,q,l,j);
     if(!ret.has(p))ret.set(p,[]);
     ret.get(p).push([q,j,v]);edges++;
     if(p<=137&&l**j<=1000) {
       const a=BigInt(p),L1=BigInt(l)**BigInt(j-1);
       let N=(a**(L1*BigInt(l))-1n)/(a**L1-1n), e=0;const qq=BigInt(q);
       while(N%qq===0n){N/=qq;e++;}
       if(e!==v)throw Error('polynomial valuation');checks++;
     }
    }
    break;
   }
  }
 }
 return [ret,edges,probes,powers,checks];
}
function independent(P,Q,Q2,l,J){
 const [c,Ps]=sieve(Math.max(P,Q2)), A=rootsTable(Ps,c,P,Q,l,J), B=residueScanTable(Ps,c,P,Q,l,J);
 const compare=(x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2];
 let states=0;for(const p of Ps){if(p>P)break;if(p<3)continue;
   const x=A[0].get(p)||[],y=B[0].get(p)||[];
   if(x.length!==y.length||JSON.stringify(x.sort(compare))!==JSON.stringify(y.sort(compare)))throw Error('factor-table mismatch '+p);
   states++;
 }
 return {l,states,edges:A[1],other:B[1],probes:B[2],powers:B[3],checks:B[4]};
}

function support95() {
 const [,P]=sieve(3000);let A=5970n,B=5969n;
 for(const p of P) if(p<1001&&p%6===5){const v=BigInt(p*(p+1));A*=v+1n;B*=v;}
 const q=P.filter(x=>x%6===1);
 return [[95,1n,1n],[37,13n,12n]].map(([k,n,d])=>{
  let a=A*n,b=B*d;for(const f of q.slice(0,k-1)){a*=BigInt(f);b*=BigInt(f-1);}
  if(a>=2n*b)throw Error('Support lower-bound product unexpectedly crossed');
  const y=q.slice(0,k).reduce((u,v)=>u*BigInt(v),1n);
  return {k,previous:q[k-2],last:q[k-1],marginLowerBillionth:String((2n*b-a)*1000000000n/b),sizeDigits:y.toString().length,minProduct:y.toString()};
 });
}
const run=[[3,6],[5,3],[7,3],[11,2]].map(([l,J])=>[pass(1000000,20000,2000000,l,J),independent(1000000,20000,2000000,l,J)]);
for(const [a,b] of run){if(a.un.length||a.edges!==b.edges||b.edges!==b.other||a.n!==b.states)throw Error('replay failure');}
console.log(JSON.stringify({run, support: support95()},null,2));
