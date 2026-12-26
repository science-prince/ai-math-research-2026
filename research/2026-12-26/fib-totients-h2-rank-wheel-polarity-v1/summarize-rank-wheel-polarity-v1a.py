"""Validate stable compact evidence from a dedicated exact-arithmetic replay."""
from pathlib import Path
from hashlib import sha256
import argparse,json
a=argparse.ArgumentParser()
a.add_argument('input',type=Path)
x=a.parse_args()
b=x.input.read_bytes();d=json.loads(b)
assert d['testedRows']==314 and d['exactFibonacciNeighborSanityChecks']==1226
keys=(0,8,16,32,64); expected=[(146,102),(172,125),(193,144),(212,161),(224,173)]
H=lambda v:sha256(v).hexdigest()
canon=lambda v:(json.dumps(v,separators=(',',':'),sort_keys=True)+'\n').encode()
out={}
for mode,vals in d['grid'].items():
    out[mode]={}
    prior=set()
    for k,pair in zip(map(str,keys),expected):
        z=vals[k]; w=d['polarityComparison'][mode][k]
        pp=z['items']; here={r['n'] for r in pp}; true={r['n'] for r in pp if r['route']==255}
        assert (z['success'],z['residual'])==(len(here),len(true))==pair and len(pp)==len(here) and w['new']==len(here)
        assert prior<=here and sorted(here)==[q['n'] for q in pp]
        prior=here
        assert len(w['newlyWinning'])==w['new']-w['old'] and set(w['newlyWinning'])<=here
        assert all(q['normalizedGapApprox']>0 and q['removedAmongEarly']<=q['tested']<=int(k) for q in pp)
        out[mode][k]=dict(signed=len(here),signedTrueResidual=len(true),unsigned=w['old'],newAgainstUnsigned=w['newlyWinning'],
                          perRowExactSHA256=H(canon(pp)),signedTrueResidualIndices=sorted(true))
d2=dict(d);del d2['seconds']
print(json.dumps(dict(scope=d['scope'],testedRows=d['testedRows'],sanityPrimeCount=d['exactFibonacciNeighborSanityChecks'],
   runtimeSeconds=d['seconds'],routeSHA256=d['routeSHA256'],fullRawBytes=len(b),fullRawSHA256=H(b),stableCanonicalResultSHA256=H(canon(d2)),matrix=out),indent=2,sort_keys=True))
