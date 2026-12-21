const result=(()=>{

let seed=0x7a7731fd; function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;}
function shuffle(li){for(let i=li.length-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[li[i],li[j]]=[li[j],li[i]]}return li}
function rows(d){let q=2*d;return Array.from({length:q},()=>Array(q).fill(0));}
const d=3,q=6,masks=Array.from({length:1<<q},(_,j)=>j).filter(j=>[...Array(q).keys()].reduce((s,i)=>s+((j>>i)&1),0)<=d), full=masks.filter(j=>[...Array(q).keys()].reduce((s,i)=>s+((j>>i)&1),0)===d);
let cases=0, fail=0, closest=-100, best=[], witness=[];
function fill(M, left,right,goal){
 let all=[];for(let x=0;x<q;x++)for(let y=0;y<q;y++)if(!M[x][y])all.push([x,y]);let n=0;
 for(let [x,y] of shuffle(all)){if(left[x]>0&&right[y]>0){M[x][y]=1;left[x]--;right[y]--;if(++n>=goal)break;}}
 return n;
}
function cost(B,C){
 let out=new Int16Array(1<<q);
 for(let mask of masks){
  let total=0;
  for(let y=0;y<q;y++){let count=0;for(let u=0;u<q;u++)if(((mask>>u)&1)===0)for(let v=0;v<q;v++)if(!B[u][v]&&!C[v][y])count++;
   total+=Math.max(0,d*d-count);}
  out[mask]=total;
 }
 return out;
}
function binaryCaps(c,cost){
 let memo=new Map;
 function go(state,k){
  if(k===0)return 0;
  let key=state.reduce((s,x)=>x+4*s,0);
  if(memo.has(key))return memo.get(key);
  let max=-1000;
  for(let z of full){
   let copy=state.map((x,i)=>x-((z>>i)&1));if(copy.some(x=>x<0))continue;
   max=Math.max(max,cost[z]+go(copy,k-1));
  }
  memo.set(key,max);return max;
 }
 return go(c,c.reduce((s,x)=>s+x,0)/d);
}
for(let t=0;t<38000;t++){
 let A=rows(d),B=rows(d),C=rows(d),da=Array(q).fill(d),db=Array(q).fill(d),dc=Array(q).fill(d),dd=Array(q).fill(d);
 let goal=t%3===0?15:12;
 if(t%2===0){
  let ar=fill(A,da,db,goal);if(ar!==goal)continue;
  fill(B,db,dc,t%3===0?3:6);
  fill(C,dc,dd,t%3===0?15:11+Math.floor(5*rnd()));
 } else {
  fill(B,db,dc,t%3===0?3:6);let ar=fill(A,da,db,goal);if(ar!==goal)continue;
  fill(C,dc,dd,t%3===0?15:11+Math.floor(5*rnd()));
 }
 let actual=cost(B,C), c=db.map((_,j)=>A.reduce((s,x)=>s+x[j],0)), left=A.map(x=>x.reduce((s,y,i)=>s+(y<<i),0));
 if(left.every(x=>x===0||full.includes(x)))continue;
 let raw=left.reduce((s,x)=>s+actual[x],0), binary=binaryCaps(c,actual);
 cases++; if(raw-binary>closest){closest=raw-binary;best=[{A,B,C,raw,binary,c,left}];}
 if(raw>binary){fail++;if(witness.length<3)witness.push({A,B,C,raw,binary,c,left});}
}
return {cases,closest,fail,best,witness};

})();
console.log(JSON.stringify(result,null,2));

