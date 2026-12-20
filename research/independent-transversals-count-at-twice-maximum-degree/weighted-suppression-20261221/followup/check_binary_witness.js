
'use strict';
const d=4,q=8,den=d**4;
function empty(){return Array.from({length:q},()=>Array(q).fill(0))}
let A=empty(),M=empty(),B=empty();
for(let x=0;x<4;x++)for(let u=2;u<6;u++)A[x][u]=1;
for(let x=4;x<6;x++)for(let u=0;u<2;u++)A[x][u]=1;
for(let u=0;u<2;u++)for(let v=0;v<2;v++)M[u][v]=1;
for(let y=0;y<6;y++)for(let a=0;a<4;a++)B[2+(y+a)%6][y]=1;
function asserts(x,m){if(!x)throw Error(m)}
const col=(a,v)=>a.reduce((s,x)=>s+x[v],0),row=(a,u)=>a[u].reduce((s,x)=>s+x,0);
for(let i=0;i<q;i++)asserts(row(A,i)<=d&&col(A,i)+row(M,i)<=d&&col(M,i)+row(B,i)<=d&&col(B,i)<=d,'degree cap');
const raw=(a,y)=>{let c=0;for(let u=0;u<q;u++)for(let v=0;v<q;v++)c+=(1-a[u])*(1-M[u][v])*(1-B[v][y]);return c;};
const deficit=a=>Array.from({length:q},(_,y)=>Math.max(0,d**2-raw(a,y))).reduce((s,x)=>s+x,0);
const original=A.reduce((s,a)=>s+deficit(a),0);
asserts(original===96,'original numerator');
const opts=[];for(let mask=0;mask<(1<<6);mask++){let a=Array.from({length:q},(_,i)=>(mask>>i)&1);if(a.reduce((s,x)=>s+x,0)===d)opts.push(a);}
let binaryValues=new Set,binaryCases=0;
function go(start,count,capacity,value){
 if(count===0){if(capacity.every(x=>x===0)){binaryCases++;binaryValues.add(value)}return;}
 for(let i=start;i<opts.length;i++){let next=capacity.map((x,j)=>x-opts[i][j]);if(next.every(x=>x>=0))go(i,count-1,next,value+deficit(opts[i]));}
}
go(0,5,Array.from({length:q},(_,u)=>col(A,u)),0);
asserts(binaryCases>0&&binaryValues.size===1&&binaryValues.has(72),'binary numerator');
console.log(JSON.stringify({d,normalizing_denominator:den,originalNumerator:original,original:"3/8",binary_cases_up_to_row_permutation:binaryCases,allBinaryNumerators:[...binaryValues],binary:"9/32"},null,2));
