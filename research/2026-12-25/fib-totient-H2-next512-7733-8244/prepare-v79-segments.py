"""Stage uniquely namespaced source-only windows; no verification or network."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json,os,re,resource
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*2**20,)*2);resource.setrlimit(resource.RLIMIT_CPU,(5,5))
p=Path(__file__).resolve().parent
out=p/'h2-cached-segments-v79'
def get(s,H):
    b=(p/s).read_bytes();assert sha256(b).hexdigest()==H,s;return b
route_sha='276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4'
table_sha='e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'
ledger_sha='fef3c57ca5057241a98cadd6f2687adc10bc9e275f13d77e6322c4b963894048'
C='h2-local-adaptive-core-v75/WiderH2AdaptiveDevCore.lean'
core_sha='20485ef28cd7e32835c4b043efb72535a082e683316b0d65be181fcaecd0f544'
get(C,core_sha)
prior=json.loads(get('h2-verified-prefix-ledger-3232.actual.json',ledger_sha));assert prior['range']==[4501,7732] and prior['total']==3232
route=get('h2-route-4501-31504-v1.bin',route_sha)
assert len(route)==27004
high={r[0]:r for r in json.loads(get('h2-adaptive-minimum-cutoff-exact.table.json',table_sha))}
assert len(high)==454

def proxy(n):
    _,B,m,_,_,rs=high[n]
    return sum(2*(B//((4 if m%2 else (2 if r%2 else 1))*r)+1) for r in rs)

def combine(op,xs,empty=None):
    if not xs:return empty
    if len(xs)==1:return xs[0]
    b=len(xs)//2
    return f'({op} {combine(op,xs[:b])} {combine(op,xs[b:])})'

def source(lo,hi):
    scope=f'WiderH2Segment{lo}'
    rb=route[lo-4501:hi-4500]
    wordbytes=bytes(255 if v>=66 else v for v in rb)
    holes=[i+lo for i,k in enumerate(wordbytes) if k==255]
    bs=[];g=[];s=0
    for n in holes:
        c=proxy(n)
        if g and (len(g)>=4 or s+c>2800):bs.append(g);g=[];s=0
        g.append(n);s+=c
    if g:bs.append(g)
    assert [n for seg in bs for n in seg]==holes
    ts=['import WiderH2AdaptiveDevCore','',f'namespace {scope}',
        'open WiderResidualData WiderResidualBatch WiderH2WindowProd','']
    packs=[]
    for i,group in enumerate(bs):
        data=[]
        for n in group:
            c,B,m,L,U,_=high[n];assert c==n and m in (n,n+1)
            data.append(f'  ⟨{n},{B},{str(m==n+1).lower()},{L},{U}⟩')
        ts += [f'private def rows{i} : List Row := [',',\n'.join(data),']','']
        for name,pred in [('bounds','staticBounds'),('primes','primeLists'),('copri','(fun r => decide (smallCoprime r))'),('wheel','wheeled'),('gap','(fun r => decide r.cheapGap)')]:
            ts += ['set_option maxRecDepth 60000 in','set_option maxHeartbeats 8000000 in',
                f'private theorem {name}{i} : rows{i}.all {pred} = true := by decide +kernel','']
        ts += [f'private def packet{i} : Packet :=',
            f'  ⟨rows{i}.map Row.n, allCertified rows{i} bounds{i} primes{i} copri{i} wheel{i} gap{i}⟩','']
        packs.append(f'packet{i}')
    ts += ['private def residualPacket : Packet := '+combine('unite',packs,'emptyPacket'),'']
    spans=[]
    for i in range(0,len(wordbytes),32):
        b=lo+i;w=wordbytes[i:i+32];k=len(w);v=int.from_bytes(w,'little')
        assert v.to_bytes(k,'little')==w
        ts += [f'private def word{b} : Nat := {v}','set_option maxRecDepth 60000 in',
            'set_option maxHeartbeats 8000000 in',
            f'private theorem checked{b} : WiderH2Route.verifyBlock {b} {k} word{b} = true := by decide +kernel',
            f'private theorem marked{b} : WiderH2VerifiedChunk.markerOK {b} {k} word{b} residualPacket.indices = true := by decide +kernel',
            f'private theorem interval{b} : Claim {b} {b+k-1} := by','  intro n lo hi',
            f'  have h := WiderH2VerifiedChunk.sound (by decide) (by decide) checked{b} marked{b}',
            f'    residualPacket.sound (n-{b}) (by omega)',f'  have hn : {b}+(n-{b})=n := by omega',
            '  simpa only [hn] using h','']
        spans.append(f'interval{b}')
    ts += [f'theorem covered : Claim {lo} {hi} := '+combine('glue',spans),'','#print axioms covered',f'end {scope}','']
    content='\n'.join(ts).encode()
    assert len(re.findall(rb'private def word\d+ : Nat := ',content))==(hi-lo+32)//32
    return scope,content,{'markerGroups':bs,'markerAPProxy':[sum(proxy(n) for n in g) for g in bs],
        'routeClasses':dict(sorted(Counter(0 if v<2 else 1 if v<34 else 2 if v<66 else 3 for v in wordbytes).items())),
        'bytesOfRoute':len(wordbytes),'routePayloadSHA256':sha256(wordbytes).hexdigest()}

out.mkdir(exist_ok=False)
rows=[];end=prior['range'][1]
for lo in range(end+1,31505,512):
    hi=min(lo+511,31504);assert lo==end+1;end=hi
    scope,b,meta=source(lo,hi);fn=scope+'.lean'
    with (out/fn).open('xb') as q:q.write(b)
    rows.append({'range':[lo,hi],'source':[fn,len(b),sha256(b).hexdigest()],
        'audit':scope+'.covered','notCompiled':True,**meta})
assert len(rows)==47 and end==31504 and sum(r['bytesOfRoute'] for r in rows)==23772
assert sum(len(z) for r in rows for z in r['markerGroups'])==274
I=[r['source'][0].split('.')[0] for r in rows];G=['import '+x for x in I]+['','open WiderH2WindowProd',
    'theorem coveredPreparedTail : Claim 7733 31504 := '+combine('glue',[r['audit'] for r in rows]),
    '#print axioms coveredPreparedTail','']
agg='\n'.join(G).encode()
with (out/'PreparedTail.lean').open('xb') as f:f.write(agg)
manifest={'scope':'static development sources only; no case or official stock verdict',
    'startAfterVerifiedLedgerSHA256':ledger_sha,'range':[7733,31504],'casesPending':23772,
    'coreSourceSHA256':core_sha,'originalRouteSHA256':route_sha,'cutoffRowTableSHA256':table_sha,
    'completeTailGlueDraft':['PreparedTail.lean',len(agg),sha256(agg).hexdigest()],
    'note':'Aggregate imports require separately compiled and audited matching .oleans; no prior proofs or official submission here.',
    'segments':rows}
raw=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode()
with (out/'MANIFEST.json').open('xb') as f:f.write(raw)
print(json.dumps({'manifestSHA256':sha256(raw).hexdigest(),'first':rows[0],'segments':len(rows),'pending':23772,'range':[7733,31504],'last':rows[-1]['range'],'maxGroupProxy':max(t for r in rows for t in r['markerAPProxy']),'allUncompiled':True},sort_keys=True))
