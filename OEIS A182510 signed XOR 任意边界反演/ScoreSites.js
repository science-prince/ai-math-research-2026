
const t0=Date.now(), ps=[0,4,5], f=[1,1,0,-1,-1,0];
const K=22, lo=15, aims=Array.from({length:K-lo+1},(_,h)=>6*2**(lo+h-2)+5);
const bitm=Array.from({length:K-lo+1},(_,h)=>1n<<BigInt(h+lo));
const count=bitm.map(()=>new Array(6).fill(0)),qs=[];
let x=0n,y=0n,h0=0;
for(let n=0;n<=aims[aims.length-1];n++){
 const kN=BigInt(n),z=(y^kN)-x, nphase=n%6;
 while(n>aims[h0])h0++;
 for(let h=h0;h<aims.length;h++){
  const k=lo+h, m=bitm[h];
  if(n>=2){
   const xx=Number(Boolean(x&m)), yy=Number(Boolean((y^kN)&m)), zz=Number(Boolean(z&m));
   if(xx+zz+1-yy>=2)count[h][nphase]++;
  }
  const p=n-(aims[h]-5);
  if(ps.includes(p)){
   const score=count[h].reduce((acc,c,j)=>acc+c*f[(nphase-j+6)%6],0);
   const literal=-(z>>(BigInt(k)+1n));
   if(BigInt(score)!==literal)throw new Error('literal vote-to-signed-score mismatch');
   const threshold=2*2**Math.floor((k-1)/4), pass=threshold<Math.abs(score);
   qs.push([k,p,n,score,threshold,pass]);
  }
 }
 x=y;y=z;
}
console.log('LITERAL_SCORE',JSON.stringify(qs),'rows',qs.length,'last',aims.at(-1),'seconds',(Date.now()-t0)/1000);
