
'use strict';
const M=[
[[2,0,0,0],[0,1,2,1],[0,0,0,2],[0,1,1,0]],
[[0,2,0,0],[2,0,0,0],[0,0,1,0],[0,0,0,1]],
[[1,1,0,0],[0,0,0,2],[0,1,2,0],[1,2,0,0]]
];
const cyc=[[0,1,3,1],[0,1,1,-1],[0,3,1,1],[0,3,2,-1],[1,2,2,1],[2,2,1,-1],[2,0,1,1],[2,0,0,-1],[2,3,0,1],[1,3,3,-1]];
function assert(x,msg){if(!x)throw Error(msg)}
function deg(N){const out=Array.from({length:4},()=>[0,0,0,0]);for(let i=0;i<3;i++)for(let a=0;a<4;a++)for(let b=0;b<4;b++){out[i][a]+=N[i][a][b];out[i+1][b]+=N[i][a][b];}return out.flat();}
assert(M.flat(2).filter(x=>x===1).length===cyc.length&&cyc.every(([i,x,y])=>M[i][x][y]===1),'all fractional edges listed');
const currentDegrees=deg(M), report=[];
assert(currentDegrees.every(x=>x<=4),'vertex cap in doubled units');
for(const t of [-1,0,1]){
 const N=M.map(a=>a.map(r=>r.slice()));
 for(let [i,x,y,s] of cyc)N[i][x][y]+=t*s;
 assert(JSON.stringify(deg(N))===JSON.stringify(currentDegrees),'degree vector');
 if(t)assert(N.flat(2).every(x=>x===0||x===2),'endpoint integrality');
 assert(N[0].flat().reduce((s,x)=>s+x,0)===10&&N[2].flat().reduce((s,x)=>s+x,0)===10,'heavy outer masses');
 let deficits=[];
 for(let x=0;x<4;x++)for(let y=0;y<4;y++){
  let c=0;for(let u=0;u<4;u++)for(let v=0;v<4;v++)c+=(2-N[0][x][u])*(2-N[1][u][v])*(2-N[2][v][y]);
  if(c<32)deficits.push({x,y,numerator:32-c});
 }
 assert(deficits.length===1&&deficits[0].x===1&&deficits[0].y===1,'one positive endpoint pair');
 assert(deficits[0].numerator===(t===0?10:8),'exact deficit');
 report.push({t,totalMassNumerator:deficits[0].numerator,totalMassDenominator:128,positiveDeficits:deficits});
}
console.log(JSON.stringify(report,null,2));
