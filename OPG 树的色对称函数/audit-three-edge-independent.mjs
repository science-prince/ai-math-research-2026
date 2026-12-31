// Independent exact Laurent encoding in base 17; no arithmetic hashing.
const powers=Array.from({length:100},(_,i)=>17n**BigInt(i));
const sig=(p,q)=>p.reduce((t,x)=>t+powers[x],0n)-q.reduce((t,x)=>t+powers[x],0n);
const get=(M,x)=>M.get(x)??0;
function whole(w,E){
 const e=sig(E.map(([i,j])=>w[i]+w[j]),E.flat().map(i=>w[i]));
 const x=sig([w.reduce((a,b)=>a+b) ],w);
 const M=new Map([[x,1]]);let n=0;
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
   const U=new Set([...E[i],...E[j]]);
   if(U.size===4)continue;
   const F=E[3-i-j];const H=[...U].map(r=>w[r]);const A=F.map(r=>w[r]);
   const D=sig([H.reduce((a,b)=>a+b),A[0]+A[1]],[...H,...A]);
   M.set(D,get(M,D)-1); n++;
 }
 M.set(e,get(M,e)+n-1);
 return M;
}
function line(M,a,b,c){
 const d0=get(M,sig([2*a,a+b,a+c],[a,a,a,a,b,c]));
 const db=get(M,sig([2*a,a+b,b+c],[a,a,a,b,b,c]));
 const dc=get(M,sig([2*a,a+c,b+c],[a,a,a,b,c,c]));
 const J=get(M,sig([2*a,a+b+c],[a,a,a,b,c]));
 return d0+2*(J+db+dc);
}
function allShapes(){
 const E=[];
 for(let a=0;a<4;a++)for(let b=0;b<4;b++){
  let d=[1,1,1,1];d[a]++;d[b]++;
  const S=[];
  for(const u of [a,b]){const v=d.indexOf(1);S.push([u,v]);d[u]--;d[v]--;}
  S.push(d.map((x,i)=>x===1?i:-1).filter(x=>x>=0));E.push(S);
 }
 return E;
}
const E=allShapes();let count=0,positive=0,withOtherDuplicate=0;
for(let a=1;a<=10;a++)for(let b=1;b<=10;b++)for(let c=b+1;c<=10;c++){
 if(a===b||a===c||2*a===b||2*a===c||c-b===a||b+c===a)continue;
 for(let x=1;x<=10;x++)for(let y=x;y<=10;y++){
  if([x,y].includes(b)||[x,y].includes(c))continue;
  const W=[b,c,x,y];
  for(const S of E){
   const u=S.filter(e=>e.includes(0)),v=S.filter(e=>e.includes(1));
   const actual=Number(x===a&&y===a&&u.length===1&&v.length===1&&
                       u.flat().includes(2)!==v.flat().includes(2)&&
                       u.flat().includes(3)!==v.flat().includes(3));
   if(line(whole(W,S),a,b,c)!==actual)throw Error(JSON.stringify({a,b,c,W,S,actual}));
   count++;
   if(actual)positive++;
   if(x===y&&x!==a)withOtherDuplicate++;
  }
 }
}
const result={typedColumns:count,actualPositiveColumns:positive,withAnotherRepeatedWeight:withOtherDuplicate,palette:"all positive weights 1-10; actual proper weights are at least 2, and shifted weights can be 1"};
if(typeof console!=='undefined')console.log(JSON.stringify(result));
