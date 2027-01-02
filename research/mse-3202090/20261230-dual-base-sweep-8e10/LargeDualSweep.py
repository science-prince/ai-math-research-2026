"""Four-worker, no-file double replay; each chunk is independently checkable."""
import concurrent.futures as F
import hashlib,json,os,subprocess,time,sys
A="\"use strict\";\nconst {createHash} = require(\"node:crypto\");\nconst t0=performance.now();\nconst L=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,6983776800];\nfunction primeList(n){\n  const a=new Uint8Array(n+1), out=[];\n  for(let p=2;p<=n;p++) if(!a[p]){\n    out.push(p);\n    if(p*p<=n) for(let j=p*p;j<=n;j+=p) a[j]=1;\n  }\n  return out;\n}\nfunction powmod(a,t,l){\n  let v=1;\n  while(t){\n    if(t%2===1) v=v*a%l;\n    a=a*a%l;\n    t=Math.floor(t/2);\n  }\n  return v;\n}\nconst tests=L.map(()=>[]);\nconst global=[];\nfor(const l of primeList(5000)){\n  if(l<5) continue;\n  const k=L.findIndex(t=>t%(l-1)===0);\n  if(k<0)continue;\n  const image=new Uint8Array(l);\n  for(let i=0;i<l;i++) image[(i*(i-1)*(i+1)+l)%l]=1;\n  let a=null;\n  if(l<=750){\n    a=new Uint8Array(l*(l-1));\n    for(let r=0;r<l;r++){\n      let v=1;\n      const b=r*(l-1);\n      for(let j=0;j<l-1;j++){\n        v=v*r%l;\n        a[b+j]=image[(v+l-r)%l];\n      }\n    }\n  }\n  if(l<=197 && image[2%l]===0) global.push(l);\n  tests[k].push({l,image,a});\n}\nfor(let k=1;k<L.length;k++) if(L[k]%L[k-1]!==0) throw new Error(\"bad nesting\");\nfunction possible(q, k, e){\n  if(k===L.length) return e;\n  const period=k===0?6:L[k-1], cap=L[k];\n  for(;e<=cap;e+=period){\n    let ok=true;\n    for(const {l,image,a} of tests[k]){\n      const r=q%l,u=(e-1)%(l-1);\n      if(!(a ? a[r*(l-1)+u] : image[(powmod(r,u+1,l)+l-r)%l])){\n        ok=false;\n        break;\n      }\n    }\n    if(ok){\n      const v=possible(q,k+1,e);\n      if(v!==0) return v;\n    }\n  }\n  return 0;\n}\nfunction assert(c,s){if(!c)throw new Error(s);}\nconst lo=Number(process.argv[2]), hi=Number(process.argv[3]);\nassert(Number.isSafeInteger(lo) && Number.isSafeInteger(hi) && 25<=lo && lo<hi && hi<=100000000001,\n       \"expected exact half-open interval 25 <= lo < hi <= 10^11+1\");\nconst first=lo+(25-lo%24)%24;\nconst n=Math.max(0,Math.ceil((hi-first)/24));\nconst sieveBases=primeList(Math.ceil(Math.sqrt(hi))).filter(p=>p>=5).map(p=>{\n  for(let t=1;t<24;t++) if((t*p+1)%24===0){\n    const v=(t*p+1)/24;\n    assert(24*v%p===1, \"bad inverse\");\n    return [p,v];\n  }\n  throw new Error(\"no inverse\");\n});\nconst block=1000000, blocks=[];\nfor(let i0=0;i0<n;i0+=block){\n  const len=Math.min(block,n-i0), b=first+24*i0, bits=new Uint8Array(len);\n  for(const [p,v] of sieveBases){\n    const j0=Math.max(0,Math.ceil((p*p-b)/24));\n    if(j0>=len)continue;\n    const residue=(p-(b%p)*v%p)%p;\n    const j=j0+(residue+p-j0%p)%p;\n    for(let k=j;k<len;k+=p)bits[k]=1;\n  }\n  let primes=0,afterGlobal=0,open=0;\n  for(let i=0;i<len;i++) if(bits[i]===0){\n    const q=b+24*i;\n    primes++;\n    if(global.some(p=>(q+1)%p===0))continue;\n    afterGlobal++;\n    const e=possible(q,0,2)||possible(q,0,4);\n    if(e){\n      open++;\n      process.stdout.write(`UNRESOLVED q=${q} e=${e} modulus=${L.at(-1)}\\n`);\n    }\n  }\n  const rec=[b,len,primes,afterGlobal,open];\n  blocks.push(rec);\n}\nconst totals=[n,0,0,0];\nfor(const a of blocks) for(let j=1;j<4;j++) totals[j]+=a[j+1];\nconst digest=createHash(\"sha256\").update(JSON.stringify(blocks)).digest(\"hex\");\nprocess.stdout.write(JSON.stringify({lo,hi,nBlocks:blocks.length,totals,tests:tests.map(x=>x.length),global,digest,wall_s:(performance.now()-t0)/1000,blocks})+\"\\n\");\nif(totals[3]) process.exitCode=1;\n"
B="\"use strict\";\nconst {createHash}=require(\"crypto\");\nconst begin=performance.now();\nconst allPeriod=6983776800;\nfunction primes(n){\n  const sieve=new Uint8Array(n+1), out=[];\n  for(let p=2;p<=n;p++)if(!sieve[p]){\n    out.push(p);\n    if(p*p<=n)for(let j=p*p;j<=n;j+=p)sieve[j]=1;\n  }\n  return out;\n}\nfunction gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}\nfunction powBySquares(a,n,l){let r=1;for(;n;n=Math.floor(n/2),a=a*a%l)if(n%2)r=r*a%l;return r;}\nconst periods=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,allPeriod];\nconst groups=periods.map(()=>[]);\nfor(const p of primes(5000)){\n  const f=p-1,k=periods.findIndex(t=>t%f===0);\n  if(p<5||k<0)continue;\n  const limb=new Uint8Array(p);\n  for(let x=0;x<p;x++)limb[(x-1)*x*(x+1)%p]=1;\n  const bits=p<=1200 ? new Uint8Array(p*f):null;\n  if(bits) for(let a=0;a<p;a++){\n    let w=a===0?0:1;\n    for(let j=0;j<f;j++,w=w*a%p) bits[a*f+j]=limb[(w+p-a)%p];\n  }\n  groups[k].push({p,f,limb,bits});\n}\nconst avoid=groups.flat().filter(o=>o.p<=197&&o.limb[2]===0).map(o=>o.p);\nlet cur=[], next=[];\nfunction survives(q){\n  cur.length=2;cur[0]=2;cur[1]=4;\n  let low=6;\n  for(let k=0;k<periods.length;k++){\n    const high=periods[k], choices=high/low, stage=groups[k];\n    next.length=0;\n    for(let ii=0;ii<cur.length;ii++) for(let j=0,e=cur[ii];j<choices;j++,e+=low){\n      let ok=true;\n      for(let h=0;h<stage.length;h++){\n        const {p,f,limb,bits}=stage[h], a=q%p, ex=e%f;\n        if(!(bits?bits[a*f+ex]:limb[(powBySquares(a,ex,p)+p-a)%p])){\n          ok=false;break;\n        }\n      }\n      if(ok)next.push(e);\n    }\n    if(!next.length)return false;\n    const tmp=cur;cur=next;next=tmp;\n    low=high;\n  }\n  return true;\n}\nconst lo=Number(process.argv[2]),hi=Number(process.argv[3]);\nif(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<25||lo>=hi||hi>100000000001)\n  throw Error(\"bad interval\");\nconst start=lo+(25-lo%24)%24,N=Math.max(0,Math.ceil((hi-start)/24));\nconst ps=primes(Math.floor(Math.sqrt(hi-1))).slice(2), B=1000000, rows=[];\nfor(let i=0;i<N;i+=B){\n  const b=start+24*i,n=Math.min(B,N-i), last=b+24*(n-1), composite=new Uint8Array(n);\n  for(const p of ps){\n    if(p*p>last)break;\n    let v=Math.max(p,Math.ceil(b/p));\n    while((v*p)%24!==1)v++;\n    for(let j=(v*p-b)/24;j<n;j+=p)composite[j]=1;\n  }\n  let count=0,pre=0,unres=0;\n  for(let j=0;j<n;j++)if(!composite[j]){\n    const q=b+24*j;\n    count++;\n    if(avoid.some(p=>(q+1)%p===0))continue;\n    pre++;\n    if(survives(q)){\n      unres++; process.stdout.write(`UNRESOLVED ${q}\\n`);\n    }\n  }\n  rows.push([b,n,count,pre,unres]);\n}\nconst digest=createHash(\"sha256\").update(JSON.stringify(rows)).digest(\"hex\");\nconst total=[0,0,0,0];\nfor(const r of rows)for(let j=0;j<4;j++)total[j]+=r[j+1];\nconsole.log(JSON.stringify({lo,hi,nBlocks:rows.length,total,digest,wall_s:(performance.now()-begin)/1000}));\nif(total[3]!==0)process.exitCode=1;\n"
start=time.monotonic()
deadline=start+1180
os.nice(4)
lo0=10000000001
hi0=100000000001
Width=5000000000
chunks=[(lo,min(hi0,lo+Width)) for lo in range(lo0,hi0,Width)]
jobs=[(i,lo,hi,typ) for i,(lo,hi) in enumerate(chunks) for typ in ('DFS','BFS')]

def task(job):
    i,lo,hi,typ=job
    remain=deadline-time.monotonic()
    if remain<=0:return {"i":i,"typ":typ,"status":"not_started"}
    cmd=['node','-',str(lo),str(hi)]
    try:
        r=subprocess.run(cmd,input=(A if typ=='DFS' else B).encode(),
                         capture_output=True,timeout=remain)
    except subprocess.TimeoutExpired:
        return {"i":i,"typ":typ,"status":"deadline"}
    lines=r.stdout.decode().splitlines()
    if r.returncode or len(lines)!=1:
        return {"i":i,"typ":typ,"status":"error","EXIT":r.returncode,
                "stdout":lines[:5],"stderr":r.stderr.decode()[:1000]}
    z=json.loads(lines[0])
    vals=z.get('totals', z.get('total'))
    assert (z['lo'],z['hi'])==(lo,hi) and vals[-1]==0
    if typ=='DFS':
        rows=z['blocks']
        assert hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()==z['digest']
        st=lo+(1-lo)%24
        for row in rows:
            assert row[0]==st and 0<row[1]<=10**6 and row[-1]==0
            st+=24*row[1]
        assert hi<=st<hi+24
    return {"i":i,"typ":typ,"status":"ok","lo":lo,"hi":hi,
            "blocks":z['nBlocks'],"totals":vals,"digest":z['digest'],
            "wall":round(z['wall_s'],3),"elapsed":round(time.monotonic()-start,3)}

records={}
print(json.dumps({"begin":lo0,"end":hi0,"chunks":len(chunks),
                  "variants":2,"max_workers":4,"stop_s":1180}),flush=True)
with F.ThreadPoolExecutor(max_workers=4) as pool:
    futures={pool.submit(task,j):j for j in jobs}
    for it in F.as_completed(futures):
        r=it.result()
        print(json.dumps(r,separators=(',',':')),flush=True)
        if r['status']=='ok':
            records.setdefault(r['i'],{})[r['typ']]=r
valid=[]
for i,(lo,hi) in enumerate(chunks):
    c=records.get(i,{})
    if len(c)==2:
        da,db=c['DFS'],c['BFS']
        assert (da['digest'],da['totals'],da['blocks'])==(db['digest'],db['totals'],db['blocks'])
        valid.append(i)
nPrefix=0
while nPrefix in valid:nPrefix+=1
print(json.dumps({"complete_pairs":valid,"prefix_end":chunks[nPrefix-1][1] if nPrefix else lo0,
                  "elapsed":round(time.monotonic()-start,3),"shard_total":len(chunks)}),flush=True)
sys.exit(0 if len(valid)==len(chunks) else 2)
