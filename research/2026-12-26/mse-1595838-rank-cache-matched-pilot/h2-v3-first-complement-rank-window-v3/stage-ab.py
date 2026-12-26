from pathlib import Path
from hashlib import sha256
import collections,json,re
D=Path(__file__).resolve().parent
B=D.parent
src,=list((B/'h2-v3-first-complement-compact-window-packets-v2/proofs').glob('*.lean'))
raw=src.read_bytes()
H=lambda b:sha256(b).hexdigest()
assert not src.is_symlink() and H(raw)=='c9e57f226101e62eb5bbf6ad2eb6fc49837b74dfa0af2463fdcd324630c2bdcb'
data=raw.decode()
frags=re.findall(r'private def rankPart\d+ : List PrimeRankEntry := \[(.*?)\n(?=set_option)',data,re.S)
pairs=[(int(p),int(r)) for ff in frags for p,r in re.findall(r'⟨(\d+),\d+,(\d+),',ff)]
assert len(pairs)==168 and len({p for p,r in pairs})==168 and all(p>0 and r>0 for p,r in pairs)
W=[(int(a),int(w),int(z)) for a,w,z in re.findall(r'^  leaf (\d+) (\d+) (\d+)',data,re.M)]
assert [a for a,w,z in W]==list(range(13365,19413,32)) and all(w==32 for a,w,z in W)
out=[]
for a,w,z in W:
    P=[(p,r) for p,r in pairs if a<=(a+w)//r*r]
    Q=[[p for p,r in P if n%r==0] for n in range(a,a+w+1)]
    assert all(T==[p for p,r in pairs if n%r==0] for n,T in enumerate(Q,a))
    C=z.to_bytes(w,'little')
    out.append(dict(base=a,width=w,routeWord=z,routeBytesSHA256=H(C),activeRankPairs=P,endpointSupports=Q,
                    residuals=[a+i for i,t in enumerate(C) if t==255],wheelRoutes=sum(2<=t<255 for t in C),
                    baseline=sum(t<2 for t in C)))
old=sum((x['width']-len(x['residuals']))*2*len(pairs) for x in out)
new=sum(len(pairs)+(x['width']+1)*len(x['activeRankPairs']) for x in out)
assert old==2009616 and new==390000
pick=[out[0],max(out,key=lambda x:x['wheelRoutes']),
      max(out,key=lambda x:len(x['activeRankPairs']))]
assert len({x['base'] for x in pick})==3
f=lambda obj:json.dumps(obj,separators=(',',':'))
def pshow(P):return '['+','.join('('+str(a)+','+str(b)+')' for a,b in P)+']'
for which in ('old','shared'):
    name='WiderH2RankAB'+('Original' if which=='old' else 'Shared')+'V1'
    s=['import '+('WiderH2AdaptiveDevCore' if which=='old' else 'WiderH2RankWindowCacheV1'),
       '',f'namespace {name}','']
    thms=[]
    for x in pick:
        a,w,z=x['base'],x['width'],x['routeWord']
        if which=='shared':
            s.append(f'private def ranks{a} : List (Nat × Nat) := '+pshow(x['activeRankPairs']))
            s.append(f'private def support{a} : List (List Nat) := '+f(x['endpointSupports']))
        t=f'exact{a}'
        thms.append(t)
        s += ['set_option maxRecDepth 60000 in','set_option maxHeartbeats 8000000 in',
              f'theorem {t} : WiderH2Route.verifyBlock {a} {w} {z} = true :=']
        if which=='old':s+=['  by decide +kernel','']
        else:
            s += [f'  WiderH2RankWindowCacheV1.cached_sound (P:=ranks{a}) (Q:=support{a})',
                  '    rfl rfl (by decide +kernel)','']
    s += [f'end {name}','']+['#print axioms '+name+'.'+t for t in thms]
    p=D/(name+'.lean');p.open('x').write('\n'.join(s)+'\n')
J=D/'RANK-WINDOW-STAGE.static.json'
J.open('x').write(json.dumps(dict(candidateInputSHA256=H(raw),rankCount=len(pairs),windowCount=len(out),width=32,
    endpointEqualityChecks=6237,allOldSupportIdentical=True,ordinaryOriginalRows=5981,residualRows=67,
    oldRankTestsProxy=old,sharedRankTestsProxy=new,ratioProxy=old/new,noMeasuredRuntimeOrRAM=True,
    noKernelNoStockNoNewCase=True,selectedAB=[x['base'] for x in pick],rows=out),indent=2,sort_keys=True)+'\n')
print(json.dumps(dict(samples=[(x['base'],x['wheelRoutes'],len(x['activeRankPairs'])) for x in pick],
    sourceSHA256={p.name:H(p.read_bytes()) for p in D.glob('*.lean')},staticSHA256=H(J.read_bytes()),
    oldRankTestsProxy=old,sharedRankTestsProxy=new),sort_keys=True))
