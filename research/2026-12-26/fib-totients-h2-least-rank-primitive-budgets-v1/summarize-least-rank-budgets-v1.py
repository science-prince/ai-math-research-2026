"""Verify and compact both exact exploratory least-rank experiments."""
from hashlib import sha256
from pathlib import Path
import json
P=Path(__file__).resolve().parent
s=(P/'sweep-rank-wheel-primitive-budgets-v1a.actual.json').read_bytes()
h=(P/'sweep-rank-wheel-primitive-budgets-hard6-v1.actual.json').read_bytes()
H=lambda b:sha256(b).hexdigest()
cj=lambda a:(json.dumps(a,sort_keys=True,separators=(',',':'))+'\n').encode()
assert H(s)=='d5b73e6926f4710db597ba25665e345f9a221820512ee1d6a9566d08a40bd3a5'
assert H(h)=='72e800b284b17122f020e1bc6a59acb57568d53cd3f026149ca93b9bdf68a5a8'
route=(P/'h2-route-4501-31504-v1.bin').read_bytes()
assert H(route)=='276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4'
ss={n for n,q in enumerate(route,4501) if q>=66}; rr={n for n,q in enumerate(route,4501) if q==255}
assert (len(ss),len(rr))==(314,263)
j=json.loads(s);l=json.loads(h)
assert j['distinctEvaluatedCandidateRanks']==1873
grid={}
for k,wants in zip((0,8,16,32),((246,195,146,247),(294,243,172,295),(303,252,193,303),(308,257,212,308))):
    x=j['summary'][str(k)]; m=x['rows'];w={z['n'] for z in m}
    assert (len(w),len(w&rr),x['previousPass'],x['combinedPass'])==wants and len(w)==len(m)
    assert all(z['n'] in ss and z['route']==route[z['n']-4501] and z['m'] in (z['n'],z['n']+1) and z['normalizedGapApprox']>0 for z in m)
    grid[k]=dict(**{y:a for y,a in x.items() if y!='rows'},exactRowsSHA256=H(cj(m)),stillMissing=sorted(ss-w))
assert grid[32]['stillMissing']==l['targeted']==[4549,5935,11570,17204,19550,29204]
lresult={}
for k in (32,64,128,256,512):
    a=l['summary'][str(k)]['rows']; assert [r['n'] for r in a]==([] if k==32 else [5935])
    lresult[k]=a
for v in [j,l]:del v['seconds']
print(json.dumps(dict(scope='Exact paper-stage arithmetic, not Lean or external validation.',hardRows=len(ss),trueResiduals=len(rr),
   completeOriginalSweep=dict(bytes=len(s),sha256=H(s),stableCanonicalSHA256=H(cj(j))),
   hardSixSweep=dict(bytes=len(h),sha256=H(h),stableCanonicalSHA256=H(cj(l))),grid=grid,residualFollowOn=lresult),indent=2,sort_keys=True))
