// Independent exact packing check for small three-block tournaments.
// No coloring, matching, or relay routines are used here.
function verify(m, internal, fs, k, forbidFlips=false) {
  let n=3*m, i=0, l=Array.from({length:n},()=>new Array(n));
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++) l[a][b]=l[b][a]=1n<<BigInt(i++);
  let directed=Array.from({length:n},()=>new Array(n).fill(false));
  let forbidden=0n, t=0;
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++){
    let g=Math.floor(a/m),h=Math.floor(b/m), ab;
    if(g===h) ab=Boolean(internal>>t++&1);
    else if(h===(g+1)%3) {
      ab=!fs[g].has((a%m)*m+b%m);
      if(!ab) forbidden|=l[a][b];
    } else {
      ab=fs[h].has((b%m)*m+a%m);
      if(ab) forbidden|=l[a][b];
    }
    directed[a][b]=ab;directed[b][a]=!ab;
  }
  const tri=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
    const mask=l[a][b]|l[b][c]|l[a][c];
    if(forbidFlips&&(mask&forbidden)!==0n)continue;
    const first=Number(directed[a][b])+Number(directed[a][c]);
    const second=Number(directed[b][a])+Number(directed[b][c]);
    if(first!==1||second!==1)tri.push(mask);
  }
  const by=Array.from({length:i},(_,b)=>tri.filter(v=>(v&(1n<<BigInt(b)))!==0n));
  const dead=new Set();
  const all=(1n<<BigInt(i))-1n;
  function go(available,target,space) {
    if(!target) return true;
    if(space<3*target)return false;
    const key=available*(1n<<8n)+BigInt(target);
    if(dead.has(key))return false;
    let best=-1,opts=null,bits=available;
    while(bits){
      let low=bits&-bits;bits-=low;
      let b=0,v=low;
      while(v>1n){v>>=1n;b++;}
      const cur=by[b].filter(t=>(t&available)===t);
      if(opts===null||cur.length<opts.length){best=b;opts=cur;if(!cur.length)break;}
    }
    if(best<0)return false;
    for(const x of opts) if(go(available^x,target-1,space-3))return true;
    if(go(available^(1n<<BigInt(best)),target,space-1))return true;
    dead.add(key);return false;
  }
  return go(all,k,i);
}
function check(b,detail){if(!b)throw Error(detail)}
function permutations(m){
  if(!m)return [[]];
  const tail=permutations(m-1);
  return tail.flatMap(a=>Array.from({length:m},(_,i)=>[...a.slice(0,i),m-1,...a.slice(i)]));
}
function matches(m){
  const seen=new Map();
  for(const p of permutations(m))for(let mask=0;mask<(1<<m);mask++){
    const l=p.flatMap((v,i)=>mask>>i&1?[i*m+v]:[]);
    seen.set(l.join(),new Set(l));
  }
  return Array.from(seen.values());
}
const empty=new Set();
let even=0,odd=0,obstruction=0,fullEvenAbove=[0,0],v;
for(let intern=0;intern<8;intern++){
  const ms=matches(2);
  for(const f of ms) {
    const k=3+Math.min(f.size,1);
    v=verify(2,intern,[f,empty,empty],k);
    if(f.size===2)fullEvenAbove[v?1:0]++;
    else {check(v,"even exact lower");even++;}
  }
  const perfect=ms.filter(f=>f.size===2);
  for(const a of perfect)for(const b of perfect)for(const c of perfect){
    check(verify(2,intern,[a,b,c],3),"even robust base");
    check(!verify(2,intern,[a,b,c],3,true),"parity obstruction");
    obstruction++;
  }
}
// Includes every matching and a mixed, deterministic sample of tournaments on the three blocks.
for(const f of matches(3))for(const intern of [0,1,42,73,85,127,170,255,341,511]){
  check(verify(3,intern,[f,empty,empty],9+f.size),"odd exact lower");
  odd++;
}
console.log({evenExact:even,oddExact:odd,threeSeamObstructions:obstruction,
             evenFullSeamAtSharpCap:{no:fullEvenAbove[0],yes:fullEvenAbove[1]}});
console.log("independent exact checks EXIT 0");