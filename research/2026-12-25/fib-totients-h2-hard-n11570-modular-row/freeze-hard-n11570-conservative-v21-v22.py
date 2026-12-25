"""Freeze exact semantically identical static sources, reusing a known checked proof idiom."""
from pathlib import Path
from hashlib import sha256
import json,re
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79'
sha64=lambda b:sha256(b).hexdigest()
def read(path,h):
    b=(P/path).read_bytes();assert sha64(b)==h,path;return b
a=read('hard-n11570-modular-wheel-v1.static.json','296e4c552859a6b86f3ad77b730936a06c04b8b3f3bf54800eb7c3f59f7e6241')
w=read('hard-n11570-typed-wheel-v1.static.json','44fb716f877315f58ecdb12c10d502800752f3dcecd0eab8be6453138e799f2f')
z=json.loads(a);j=json.loads(w)
p=read('h2-cached-segments-v79/'+z['source'][0],z['source'][2]).decode()
q=read('h2-cached-segments-v79/'+j['source'][0],j['source'][2]).decode()
assert z['source']==j['prerequisiteSource'] and j['exactArithmeticReplaySHA256']==sha64(a)
old='  rw [List.all_append,h,g]\n  rfl'
assert p.count(old)==1
p=p.replace(old,'  simp only [List.all_append,h,g,Bool.true_and]')
assert p.count('WiderHardData11570V19')==2
p=p.replace('WiderHardData11570V19','WiderHardData11570V21')
assert q.count('WiderHardData11570V19')==2 and q.count('WiderHardWheel11570V20')==2
q=q.replace('WiderHardData11570V19','WiderHardData11570V21').replace('WiderHardWheel11570V20','WiderHardWheel11570V22')
def put(desc,x):
    f=D/(desc+'.lean');raw=x.encode();f.open('xb').write(raw)
    found=re.findall(r'^#print axioms (\w+)$',x,re.M)
    assert len(found)==len(set(found))
    return dict(source=[f.name,len(raw),sha64(raw)],expectedAudits=sorted(desc+'.'+v for v in found))
v1=put('WiderHardData11570V21',p)
v2=put('WiderHardWheel11570V22',q)
assert len(v1['expectedAudits'])==21 and len(v2['expectedAudits'])==34
print(json.dumps(dict(caseIndex=11570,scope='Static sources and exact numerical inputs only, no local Lean verdict.',
    dataSource=v1,perWheelAndFinalSource=v2,modularArithmeticReplaySHA256=sha64(a),typedPriorStaticSHA256=sha64(w),
    originalStreamTotals=z['originalStreamTotals'],leastShortEligibleThreshold=z['threshold'],verifiedH2CasesAdded=0,
    sourceOnlyChanges=['V21 joins certified small blocks using already verified simp-only rather than sequential rw then rfl',
                       'V22 refers to exactly V21 with unchanged numeric coefficient and theorem literals']),indent=2,sort_keys=True))
