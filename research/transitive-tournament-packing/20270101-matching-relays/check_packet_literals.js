// Exact, independent checker for the finite transaction certificates.
// Enumerate all completions of each triple's internal orientations.
const fs=require("node:fs"), E=process.env.TT3_TEST_CERTIFICATES;
const D=JSON.parse(E??fs.readFileSync(process.argv[2]??"packet_certificates.json","utf8"));
const fail=(p,m)=>{if(!p)throw Error(m)};
let cases=0, completions=0;
for(const {m,f,g,ts} of D.packets){
  const n=3*m, expected=3*m*(m-1)/2+Math.min(m,f+g);
  fail(ts.length===expected,"wrong count");
  const repaired=new Uint8Array(n*n), threshold=[f,g,0];
  for(const t of ts){
    fail(new Set(t).size===3&&t.every(x=>Number.isInteger(x)&&x>=0&&x<n),"bad triple");
    const edges=[[0,1],[0,2],[1,2]];
    const flags=edges.map(([i,j])=>{
      const v=t[i],w=t[j], a=Math.floor(v/m),b=Math.floor(w/m);
      const k=n*Math.min(v,w)+Math.max(v,w);
      fail(!repaired[k]++,"duplicate pair");
      if(a===b)return null;
      if((a+1)%3===b)return !(v%m===w%m&&v%m<threshold[a]);
      fail((b+1)%3===a,"unknown interface");
      return w%m===v%m&&w%m<threshold[b];
    });
    const unknown=flags.reduce((s,x)=>s+Number(x===null),0);
    for(let mask=0;mask<1<<unknown;mask++){
      let j=0, d=[0,0,0];
      flags.forEach((o,k)=>{
        const [a,b]=edges[k];
        const send=o===null?Boolean((mask>>j++)&1):o;
        ++d[send?a:b];
      });
      fail(Math.max(...d)===2,"non-transitive orientation");
      completions++;
    }
  }
  cases++;
}
for(const {n,hole,triples,chosen_groups} of D.pairwise_balanced_designs){
  const counts=new Uint8Array(n*n);
  const blocks=new Set(triples.map(t=>t.join(",")));
  const nominate=new Set();
  for(const t of [hole,...triples]){
    fail(t.length%2===1&&new Set(t).size===t.length,"repeated PBD point");
    for(let i=0;i<t.length;i++) for(let j=i+1;j<t.length;j++){
      const a=Math.min(t[i],t[j]),b=Math.max(t[i],t[j]);
      fail(0<=a&&b<n,"PBD point out of range");
      ++counts[n*a+b];
    }
  }
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)fail(counts[n*a+b]===1,"PBD pair not covered exactly once");
  for(const t of chosen_groups){
    fail(blocks.has(t.join(",")),"missing requested PBD block");
    for(const a of t){fail(!nominate.has(a),"overlapping PBD packets");nominate.add(a);}
  }
  fail(nominate.size===3*Math.floor(n/3),"not maximum packet count");
}
console.log({cases,completions,fullPBDs:D.pairwise_balanced_designs.length});
console.log("Node literal verification EXIT 0");