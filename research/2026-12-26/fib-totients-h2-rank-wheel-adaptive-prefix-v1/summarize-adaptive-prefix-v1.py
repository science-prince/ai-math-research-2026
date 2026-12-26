"""Check and compact the independently reproducible exact arithmetic evidence, without Lean."""
from hashlib import sha256
from pathlib import Path
import argparse,json,re
a=argparse.ArgumentParser()
a.add_argument('raw',type=Path)
opt=a.parse_args()
b=opt.raw.read_bytes()
z=json.loads(b)
assert z['testedRows']==314 and z['routeSHA256']=='276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4'
ck=dict(raw=[(50,23),(67,37),(86,54),(113,71),(154,110)],**{'small-front':[(50,23),(67,37),(86,54),(114,72),(154,110)]})
sha=lambda buf:sha256(buf).hexdigest()
D=lambda x:(json.dumps(x,separators=(',',':'),sort_keys=True)+'\n').encode()
p={}
S={}
for group,table in ck.items():
    rows=z['grid'][group]
    p[group]={}
    S[group]={}
    prev=set()
    for j,(k,target) in enumerate(zip(map(str,(0,8,16,32,64)),table)):
        t=rows[k]
        m=t['items']
        r={x['n'] for x in m}
        h={x['n'] for x in m if x['route']==255}
        assert target==(len(r),len(h))==(t['success'],t['residual']) and len(r)==len(m) and prev<=r
        prev=r
        S[group][k]=r
        assert [x['n'] for x in m]==sorted(r)
        assert all(x['m'] in (x['n'],x['n']+1) and 0<=x['removedAmongEarly']<=x['tested']<=int(k) and x['normalizedGapApprox']>0 for x in m)
        assert all(re.fullmatch('[0-9a-f]{64}',x['minimumCrossMarginSHA']) and re.fullmatch('[0-9a-f]{64}',x['testedPrefixAndResidueSHA']) for x in m)
        p[group][k]={key:val for key,val in t.items() if key!='items'}
        p[group][k]['rowsExactSHA256']=sha(D(m))
        p[group][k]['residualIndices']=sorted(h)
assert S['raw']['0']==S['small-front']['0'] and all(S['raw'][k]<=S['small-front'][k] for k in S['raw'])
for g,items in S.items():
    for k,r in items.items():
        q=p[g][k]
        assert q['newAgainstWheel1001']==sorted(r-S['raw']['0'])
        assert q['currentV33Markers']==sorted(r&{17569,17645,17744,17919})
        assert q['nextV34Markers']==sorted(r&{17989,18151,18290,18326,18332,18409,18425})
d=dict(z);del d['seconds']
print(json.dumps(dict(scope=z['scope'],testedRows=z['testedRows'],routeSHA256=z['routeSHA256'],v2SHA256=z['v2SHA256'],
    seconds=z['seconds'],fullActualBytes=len(b),fullActualSHA256=sha(b),stableCanonicalFullResultSHA256=sha(D(d)),grid=p),indent=2,sort_keys=True))
