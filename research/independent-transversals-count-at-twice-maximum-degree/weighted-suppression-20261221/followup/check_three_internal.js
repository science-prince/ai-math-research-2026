const result=(()=>{

let seed=0x88d6f513;
function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
let cases=0, failures=0, witnesses=[], maxRatio=0,maxdata;
function test(A,B,C,D,d,m){
 const q=2*d, den=d*d*d*m*m*m*m;
 let r=A.reduce((s,x)=>s+x,0);if(!r)return;
 let vec=new Float64Array(q), vec2=new Float64Array(q);
 for(let i=0;i<q;i++)for(let j=0;j<q;j++)vec[j]+=(m-A[i])*(m-B[i][j]);
 for(let i=0;i<q;i++)for(let j=0;j<q;j++)vec2[j]+=vec[i]*(m-C[i][j]);
 let rem=0, nums=[];
 for(let y=0;y<q;y++){let c=0;for(let j=0;j<q;j++)c+=vec2[j]*(m-D[j][y]);nums.push(c);rem+=Math.max(0,den-c);}
 cases++;
 if(rem*m/(den*r)>maxRatio){maxRatio=rem*m/(den*r);maxdata={d,m,A,B,C,D,r,rem,den,nums};}
 if(rem*m>den*r){failures++;if(witnesses.length<2)witnesses.push({d,m,A,B,C,D,r,rem,den,nums});}
}
for(let d=1;d<=7;d++)for(let m of [1,4])for(let t=0;t<3000;t++){
 let q=2*d, A=new Array(q).fill(0), M=Array.from({length:3},()=>Array.from({length:q},()=>new Array(q).fill(0))), deg=Array.from({length:4},()=>new Int8Array(q));
 let pools=Array.from({length:3},()=>[]);for(let i=0;i<3;i++)for(let x=0;x<q;x++)for(let y=0;y<q;y++)pools[i].push([i,x,y]);
 function shuffle(list){for(let i=list.length-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[list[i],list[j]]=[list[j],list[i]]}return list;}
 let density=t%6===0?[0.97,0.22,0.94]:t%6===1?[0.24,0.90,0.24]:t%6===2?[0.72,0.72,0.72]:t%6===3?[0.9,0.40,0.9]:t%6===4?[0.30,0.95,0.8]:[rnd(),rnd(),rnd()];
 let target=1+Math.floor(rnd()*(d*m)), ids=shuffle(Array.from({length:q},(_,i)=>i));
 if(t%2===0){for(let i of ids){let a=Math.min(target,1+Math.floor(rnd()*m));A[i]=a;deg[0][i]+=a;target-=a;if(!target)break;}}
 let edges=t%3===0?shuffle([...pools[0],...pools[1],...pools[2]]):t%3===1?[...shuffle(pools[0]),...shuffle(pools[1]),...shuffle(pools[2])]:[...shuffle(pools[1]),...shuffle(pools[2]),...shuffle(pools[0])];
 for(let [i,x,y] of edges){
 let a=Math.min(d*m-deg[i][x],d*m-deg[i+1][y],1+Math.floor(rnd()*m));if(a>0&&rnd()<density[i]){deg[i][x]+=a;deg[i+1][y]+=a;M[i][x][y]=a;}
 }
 if(t%2===1)for(let i of ids){let a=Math.min(target,d*m-deg[0][i],1+Math.floor(rnd()*m));A[i]=a;target-=a;if(!target)break;}
 test(A,...M,d,m);
}
return {cases,failures,maxRatio,maxdata,witnesses};

})();
console.log(JSON.stringify(result,null,2));

