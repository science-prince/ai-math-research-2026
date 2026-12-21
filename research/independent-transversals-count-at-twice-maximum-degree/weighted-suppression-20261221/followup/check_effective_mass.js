const result=(()=>{

let seed=0xa3ab24bc;
function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
let tested=0, light=0, heavy=0, minSlack=[1e9,1e9], bothHeavy=0, biggest=0,bigdata,failures=0;
function test(d,m,A,B,C){
 let q=2*d, denom=d*d*m*m*m; let z=Array.from({length:q},()=>new Array(q).fill(0));
 const count=M=>M.flat().reduce((a,x)=>a+x,0); const lhs=count(A)/(m*d*d),rhs=count(C)/(m*d*d); if(lhs<=1||rhs<=1)return; bothHeavy++; const E=B.reduce((s,row)=>s+row.reduce((a,x)=>a+x,0),0)/(m*d*d);
 tested++; if(E<=1)light++;else heavy++;
 for(let x=0;x<q;x++)for(let y=0;y<q;y++){let c=0;for(let u=0;u<q;u++)for(let v=0;v<q;v++)c+=(m-A[x][u])*(m-B[u][v])*(m-C[v][y]);
 z[x][y]=Math.max(0,denom-c);}
 let tot=z.flat().reduce((s,x)=>s+x,0)/(denom*d*d);if(tot>biggest){biggest=tot;bigdata={d,m,lhs,rhs,E,A,B,C,tot};}if(tot>1)failures++;
 for(let x=0;x<q;x++){let row=z[x].reduce((s,k)=>s+k,0)*m, cap=A[x].reduce((s,k)=>s+k,0)*denom; if(row>cap)throw new Error(JSON.stringify({A,B,C,E,x,row,cap}));if(cap>0)minSlack[E<=1?0:1]=Math.min(minSlack[E<=1?0:1],(cap-row)/cap);}
 for(let y=0;y<q;y++){let col=z.reduce((s,r)=>s+r[y],0)*m, cap=C.reduce((s,r)=>s+r[y],0)*denom; if(col>cap)throw new Error(JSON.stringify({A,B,C,E,y,col,cap}));}
}
for(let mask=0;mask<4096;mask++){
 let q=2,d=1,m=1, T=Array.from({length:3},(_,i)=>Array.from({length:q},(_,x)=>Array.from({length:q},(_,y)=>(mask>>(i*4+x*2+y))&1)));
 let ds=new Uint8Array(8); for(let i=0;i<3;i++)for(let x=0;x<q;x++)for(let y=0;y<q;y++)if(T[i][x][y]){ds[2*i+x]++;ds[2*(i+1)+y]++}
 if(ds.every(a=>a<=1))test(d,m,...T);
}
for(let d=1;d<=8;d++)for(let m of [1,2,4,10])for(let trial=0;trial<3000;trial++){
 let q=2*d, T=Array.from({length:3},()=>Array.from({length:q},()=>new Array(q).fill(0))), ds=new Int16Array(4*q);
 let pool=[];for(let i=0;i<3;i++)for(let x=0;x<q;x++)for(let y=0;y<q;y++)pool.push([i,x,y]);
 let mode=trial%4, t=rnd(), density=mode===0?[.70,.15,.70]:mode===1?[.16,.88,.16]:mode===2?[0.1+.8*t,0.1+.8*(1-t),.7]:[.45,.45,.45];
 if(mode===1){let first=pool.filter(a=>a[0]===1), last=pool.filter(a=>a[0]!==1);for(let p of [first,last])for(let i=p.length-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[p[i],p[j]]=[p[j],p[i]]}pool=[...first,...last];}
 else for(let i=pool.length-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[pool[i],pool[j]]=[pool[j],pool[i]];}
 for(let [i,x,y] of pool){
 let p=i*q+x,r=(i+1)*q+y;
 let w=Math.min(d*m-ds[p],d*m-ds[r],1+Math.floor(rnd()*m));
 if(w&&rnd()<density[i]){T[i][x][y]=w;ds[p]+=w;ds[r]+=w;}
 }
 test(d,m,...T);
}
return {tested,bothHeavy,biggest,failures,bigdata};

})();
console.log(JSON.stringify(result,null,2));

