
const fs=require('node:fs');
const x=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const fn=fs.readFileSync(process.argv[3],"utf8");
const gr=fs.readFileSync(process.argv[4],"utf8");
const g=Function(fn)(),r=Function("cfg",gr);
const chart=[];
const hi=Function(fn.replace("GRAPH_BUDGET:750","GRAPH_BUDGET:7000"))();
function check(g,c){
 const d=g.d;
 const usage=7*d+c.L.reduce((a,t)=>a+Math.max(0,Math.min(d,2*g.fineAngle(t,5013)-d)),0);
 if(c.L.some((x,i)=>x>c.H[i]))return {closed:true,n:0,tag:"empty"};
 if(c.H[0]**2+c.H[1]**2<4e6)return {closed:true,n:0,tag:"pyth"};
 if(usage>1e6)return {closed:true,n:0,tag:"charge"};
 for(let i=0;i<7;i++)for(let j=i+1;j<8;j++)if(g.finePair(c.L,c.H,i,j)>500000)return {closed:true,n:0,tag:"pair"};
 const s=g.certifyOrder(c.L,c.H,3,true,6);
 return {closed:!s.answer,n:s.stateNodes,tag:"rank-labeled",cuts:s.contactCuts,full:s.fullCount,w:!!s.witness};
}
for(const u of x.chart_inputs)for(const c of u.branches){
 const a=check(g,c);
 const b=a.n>750?check(hi,c):a;
 chart.push({h:u.h,small:c.small,low:a,final:b});
}
const radial=x.radial_inputs.map(({A,B})=>{
 const z=[];
 for(const contact of [false,true]){
  const initial=[[[...A,...Array(7).fill(5013)],[...B,...Array(7).fill(5013)],0]];
  const cfg={argv:[0,0,7,3000,1,115,1000000,0,1000,4216,25,650,"","alternate",2,5013,JSON.stringify(initial)],
    env:{COUNT_ONLY:"1",CONTRACT:"1",NARROW7:"1",GAP_DP:"hybrid",GAP_WINDOWS:"full",GAP_DEDUPE:"1",
      GRAPH_BUDGET:"2000",FIVE_PROJ:"two",WIDE:"500",CONTACT:contact?"1":""}};
  z.push(r(cfg));
 }
 return z;
});
console.log(JSON.stringify({chart,radial}));
