"""Bounded contiguous dual sweep. In-memory jobs; stdout is the sole evidence stream."""
import base64,gzip,hashlib,json,os,selectors,subprocess,sys,time

SOURCES=dict([["DFS","\"use strict\";\nconst {createHash} = require(\"node:crypto\");\nconst t0=performance.now();\nconst L=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,6983776800];\nfunction primeList(n){\n  const a=new Uint8Array(n+1), out=[];\n  for(let p=2;p<=n;p++) if(!a[p]){\n    out.push(p);\n    if(p*p<=n) for(let j=p*p;j<=n;j+=p) a[j]=1;\n  }\n  return out;\n}\nfunction powmod(a,t,l){\n  let v=1;\n  while(t){\n    if(t%2===1) v=v*a%l;\n    a=a*a%l;\n    t=Math.floor(t/2);\n  }\n  return v;\n}\nconst tests=L.map(()=>[]);\nconst global=[];\nfor(const l of primeList(5000)){\n  if(l<5) continue;\n  const k=L.findIndex(t=>t%(l-1)===0);\n  if(k<0)continue;\n  const image=new Uint8Array(l);\n  for(let i=0;i<l;i++) image[(i*(i-1)*(i+1)+l)%l]=1;\n  let a=null;\n  if(l<=750){\n    a=new Uint8Array(l*(l-1));\n    for(let r=0;r<l;r++){\n      let v=1;\n      const b=r*(l-1);\n      for(let j=0;j<l-1;j++){\n        v=v*r%l;\n        a[b+j]=image[(v+l-r)%l];\n      }\n    }\n  }\n  if(l<=197 && image[2%l]===0) global.push(l);\n  tests[k].push({l,image,a});\n}\nfor(let k=1;k<L.length;k++) if(L[k]%L[k-1]!==0) throw new Error(\"bad nesting\");\nfunction possible(q, k, e){\n  if(k===L.length) return e;\n  const period=k===0?6:L[k-1], cap=L[k];\n  for(;e<=cap;e+=period){\n    let ok=true;\n    for(const {l,image,a} of tests[k]){\n      const r=q%l,u=(e-1)%(l-1);\n      if(!(a ? a[r*(l-1)+u] : image[(powmod(r,u+1,l)+l-r)%l])){\n        ok=false;\n        break;\n      }\n    }\n    if(ok){\n      const v=possible(q,k+1,e);\n      if(v!==0) return v;\n    }\n  }\n  return 0;\n}\nfunction assert(c,s){if(!c)throw new Error(s);}\nconst lo=Number(process.argv[2]), hi=Number(process.argv[3]);\nassert(Number.isSafeInteger(lo) && Number.isSafeInteger(hi) && 25<=lo && lo<hi && hi<=1378935720698,\n       \"expected exact half-open interval 25 <= lo < hi <= 1378935720698\");\nconst first=lo+(25-lo%24)%24;\nconst n=Math.max(0,Math.ceil((hi-first)/24));\nconst sieveBases=primeList(Math.ceil(Math.sqrt(hi))).filter(p=>p>=5).map(p=>{\n  for(let t=1;t<24;t++) if((t*p+1)%24===0){\n    const v=(t*p+1)/24;\n    assert(24*v%p===1, \"bad inverse\");\n    return [p,v];\n  }\n  throw new Error(\"no inverse\");\n});\nconst block=1000000, blocks=[];\nfor(let i0=0;i0<n;i0+=block){\n  const len=Math.min(block,n-i0), b=first+24*i0, bits=new Uint8Array(len);\n  for(const [p,v] of sieveBases){\n    const j0=Math.max(0,Math.ceil((p*p-b)/24));\n    if(j0>=len)continue;\n    const residue=(p-(b%p)*v%p)%p;\n    const j=j0+(residue+p-j0%p)%p;\n    for(let k=j;k<len;k+=p)bits[k]=1;\n  }\n  let primes=0,afterGlobal=0,open=0;\n  for(let i=0;i<len;i++) if(bits[i]===0){\n    const q=b+24*i;\n    primes++;\n    if(global.some(p=>(q+1)%p===0))continue;\n    afterGlobal++;\n    const e=possible(q,0,2)||possible(q,0,4);\n    if(e){\n      open++;\n      process.stdout.write(`UNRESOLVED q=${q} e=${e} modulus=${L.at(-1)}\\n`);\n    }\n  }\n  const rec=[b,len,primes,afterGlobal,open];\n  blocks.push(rec);\n}\nconst totals=[n,0,0,0];\nfor(const a of blocks) for(let j=1;j<4;j++) totals[j]+=a[j+1];\nconst digest=createHash(\"sha256\").update(JSON.stringify(blocks)).digest(\"hex\");\nprocess.stdout.write(JSON.stringify({lo,hi,nBlocks:blocks.length,totals,tests:tests.map(x=>x.length),global,digest,wall_s:(performance.now()-t0)/1000,blocks})+\"\\n\");\nif(totals[3]) process.exitCode=1;\n"],["BFS","\"use strict\";\nconst {createHash}=require(\"crypto\");\nconst begin=performance.now();\nconst allPeriod=6983776800;\nfunction primes(n){\n  const sieve=new Uint8Array(n+1), out=[];\n  for(let p=2;p<=n;p++)if(!sieve[p]){\n    out.push(p);\n    if(p*p<=n)for(let j=p*p;j<=n;j+=p)sieve[j]=1;\n  }\n  return out;\n}\nfunction gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}\nfunction powBySquares(a,n,l){let r=1;for(;n;n=Math.floor(n/2),a=a*a%l)if(n%2)r=r*a%l;return r;}\nconst periods=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,allPeriod];\nconst groups=periods.map(()=>[]);\nfor(const p of primes(5000)){\n  const f=p-1,k=periods.findIndex(t=>t%f===0);\n  if(p<5||k<0)continue;\n  const limb=new Uint8Array(p);\n  for(let x=0;x<p;x++)limb[(x-1)*x*(x+1)%p]=1;\n  const bits=p<=1200 ? new Uint8Array(p*f):null;\n  if(bits) for(let a=0;a<p;a++){\n    let w=a===0?0:1;\n    for(let j=0;j<f;j++,w=w*a%p) bits[a*f+j]=limb[(w+p-a)%p];\n  }\n  groups[k].push({p,f,limb,bits});\n}\nconst avoid=groups.flat().filter(o=>o.p<=197&&o.limb[2]===0).map(o=>o.p);\nlet cur=[], next=[];\nfunction survives(q){\n  cur.length=2;cur[0]=2;cur[1]=4;\n  let low=6;\n  for(let k=0;k<periods.length;k++){\n    const high=periods[k], choices=high/low, stage=groups[k];\n    next.length=0;\n    for(let ii=0;ii<cur.length;ii++) for(let j=0,e=cur[ii];j<choices;j++,e+=low){\n      let ok=true;\n      for(let h=0;h<stage.length;h++){\n        const {p,f,limb,bits}=stage[h], a=q%p, ex=e%f;\n        if(!(bits?bits[a*f+ex]:limb[(powBySquares(a,ex,p)+p-a)%p])){\n          ok=false;break;\n        }\n      }\n      if(ok)next.push(e);\n    }\n    if(!next.length)return false;\n    const tmp=cur;cur=next;next=tmp;\n    low=high;\n  }\n  return true;\n}\nconst lo=Number(process.argv[2]),hi=Number(process.argv[3]);\nif(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||lo<25||lo>=hi||hi>1378935720698)\n  throw Error(\"bad interval\");\nconst start=lo+(25-lo%24)%24,N=Math.max(0,Math.ceil((hi-start)/24));\nconst ps=primes(Math.floor(Math.sqrt(hi-1))).slice(2), B=1000000, rows=[];\nfor(let i=0;i<N;i+=B){\n  const b=start+24*i,n=Math.min(B,N-i), last=b+24*(n-1), composite=new Uint8Array(n);\n  for(const p of ps){\n    if(p*p>last)break;\n    let v=Math.max(p,Math.ceil(b/p));\n    while((v*p)%24!==1)v++;\n    for(let j=(v*p-b)/24;j<n;j+=p)composite[j]=1;\n  }\n  let count=0,pre=0,unres=0;\n  for(let j=0;j<n;j++)if(!composite[j]){\n    const q=b+24*j;\n    count++;\n    if(avoid.some(p=>(q+1)%p===0))continue;\n    pre++;\n    if(survives(q)){\n      unres++; process.stdout.write(`UNRESOLVED ${q}\\n`);\n    }\n  }\n  rows.push([b,n,count,pre,unres]);\n}\nconst digest=createHash(\"sha256\").update(JSON.stringify(rows)).digest(\"hex\");\nconst total=[0,0,0,0];\nfor(const r of rows)for(let j=0;j<4;j++)total[j]+=r[j+1];\nconsole.log(JSON.stringify({lo,hi,nBlocks:rows.length,total,digest,wall_s:(performance.now()-begin)/1000}));\nif(total[3]!==0)process.exitCode=1;\n"]])
LO=153448270254
WIDTH=5_000_000_000
SHARDS=18
END=LO+WIDTH*SHARDS
INNER_LIMIT=1168.0
OUTER_HARD_LIMIT=1180
T0=time.monotonic()

def now():
    return time.monotonic()-T0

def out(obj):
    print(json.dumps(obj,separators=(',',':')),flush=True)

def packed(b):
    return base64.b64encode(gzip.compress(b,mtime=0)).decode('ascii')

selector=selectors.DefaultSelector()
active={}
reports={}
okpairs={}
next_shard=0
stop_cause=None
stop_at=None

def launch(i):
    lo=LO+WIDTH*i
    hi=lo+WIDTH
    out({"kind":"launch","i":i,"lo":lo,"hi":hi,"elapsed_s":round(now(),3)})
    for engine,code in SOURCES.items():
        p=subprocess.Popen(["node","-",str(lo),str(hi)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        state={"p":p,"lo":lo,"hi":hi,"start":time.monotonic(),"stdout":bytearray(),"stderr":bytearray(),"eof":set()}
        key=(i,engine)
        active[key]=state
        for name in ("stdout","stderr"):
            stream=getattr(p,name)
            selector.register(stream,selectors.EVENT_READ,(key,name))
        try:
            p.stdin.write(code.encode("utf-8"))
            p.stdin.close()
        except BrokenPipeError:
            pass

def stop(reason):
    global stop_cause,stop_at
    if stop_cause is not None:return
    stop_cause=reason
    stop_at=now()
    out({"kind":"halt","reason":reason,"elapsed_s":round(stop_at,3)})
    for a in active.values():
        if a["p"].poll() is None:
            a["p"].terminate()

def complete(key,state):
    i,engine=key
    del active[key]
    p=state["p"]
    code=p.wait()
    raw=bytes(state["stdout"])
    error=bytes(state["stderr"])
    rec=None
    try:
        rec=json.loads(raw.splitlines()[-1])
    except (ValueError,IndexError):
        pass
    gate={"kind":"engine","i":i,"engine":engine,"lo":state["lo"],"hi":state["hi"],
       "exit":code,"wall_s":round(time.monotonic()-state["start"],3),
       "elapsed_s":round(now(),3),"stdout_gz":packed(raw),"stderr_gz":packed(error)}
    if rec is not None:
        gate.update(totals=rec.get("totals",rec.get("total")),nBlocks=rec.get("nBlocks"),digest=rec.get("digest"))
    reports[key]=gate
    out(gate)
    if gate.get("totals",[0,0,0,0])[-1] or b"UNRESOLVED " in raw:
        stop("survivor")
    if stop_cause is None and (code!=0 or rec is None):
        stop("engine-error-or-resource-loss")
    if not all((i,e) in reports for e in SOURCES):
        return False
    a,b=(reports[(i,e)] for e in ("DFS","BFS"))
    vals=("lo","hi","totals","nBlocks","digest")
    if (
        a["exit"]==b["exit"]==0
        and all(a.get(k)==b.get(k) for k in vals)
        and "totals" in a and a["totals"][-1]==0
        and a["totals"][0]==(a["hi"]-2)//24-(a["lo"]-2)//24
    ):
        okpairs[i]=a["hi"]
        L=0
        while L in okpairs:L+=1
        out({"kind":"pair","i":i,**{k:a[k] for k in vals},"elapsed_s":round(now(),3),
             "prefix_end_exclusive":LO+WIDTH*L})
        return True
    if stop_cause is None:stop("mismatch")
    return False

out({"kind":"begin","lo":LO,"hi":END,"shard_width":WIDTH,"shards":SHARDS,"workers":4,
     "hard_limit_s":OUTER_HARD_LIMIT,"inner_limit_s":INNER_LIMIT,
     "source_sha256":{n:hashlib.sha256(v.encode()).hexdigest() for n,v in SOURCES.items()}})
try:
    for i in range(min(2,SHARDS)):
        launch(i)
        next_shard+=1
    while active:
        if stop_cause is None and now()>=INNER_LIMIT:stop("wall-time")
        if stop_at is not None and now()>stop_at+2:
            for a in active.values():
                if a["p"].poll() is None:a["p"].kill()
        for k,_ in selector.select(timeout=.15):
            key,name=k.data
            state=active[key]
            data=os.read(k.fd,65536)
            if data:
                state[name].extend(data)
                if name=="stdout" and b"UNRESOLVED " in state[name]:
                    stop("survivor")
            else:
                selector.unregister(k.fileobj)
                k.fileobj.close()
                state["eof"].add(name)
        for key,state in list(active.items()):
            if len(state["eof"])==2 and state["p"].poll() is not None:
                paired=complete(key,state)
                if paired and stop_cause is None and next_shard<SHARDS:
                    if now()>=INNER_LIMIT:stop("wall-time")
                    else:
                        launch(next_shard)
                        next_shard+=1
except (OSError,KeyboardInterrupt) as e:
    stop(type(e).__name__)
    for a in active.values():
        if a["p"].poll() is None:a["p"].kill()
    out({"kind":"exception","error":str(e)})
finally:
    L=0
    while L in okpairs:L+=1
    out({"kind":"end","reason":stop_cause or "planned-end","matched":sorted(okpairs),
          "prefix_end_exclusive":LO+WIDTH*L,"launched":next_shard,"planned":SHARDS,
          "elapsed_s":round(now(),3)})
sys.exit(0 if len(okpairs)==SHARDS and stop_cause is None else 2)
