"""Preserve all multi-AP witnesses and change only lengths normalization and audit visibility."""
from hashlib import sha256
from pathlib import Path
import json
P=Path(__file__).resolve().parent
def H(x):return sha256(x).hexdigest()
def get(n,h):
    p=P/n;b=p.read_bytes();assert not p.is_symlink() and H(b)==h,p;return b
s=get('WiderRankWheel31310MultiV1.lean','6bac85437c9a9f815b3f30b8594825a94c2f17c7e0a28a4b459ada79b21b95cf').decode()
ph='09549055977f4ed8c8b0eee320cfd6a774919039b3be019c2a05011df0bb3bfb'
v=json.loads(get('n31310-multi-v1.local.actual.json',ph))
assert v['exit']==1 and v['guard'] is None and not v['strictNewOriginalComparisonVerified'] and v['verifiedUniqueAfter']==14498
assert len(v['diagnostics'])==2 and 'unsolved goals' in v['diagnostics'][0] and 'simp argument is unused' in v['diagnostics'][1]
std={'propext','Classical.choice','Quot.sound'}
assert set(v['parsedAudits']['WiderRankWheel31310MultiV1.coverage'])<=std and set(v['parsedAudits']['WiderRankWheel31310MultiV1.nodupXs'])<=std
k,=[x for x in v['parsedAudits'] if x.endswith('.twoGroupsDisjoint')]
assert set(v['parsedAudits'][k])<=std and not v['parsedAudits']['WiderRankWheel31310MultiV1.exactGap']
s=s.replace('WiderRankWheel31310MultiV1','WiderRankWheel31310MultiV2')
s=s.replace('private theorem twoGroupsDisjoint','theorem twoGroupsDisjoint')
for q,slots,c,old in ((62,2920,73,'if_pos rfl'),(202,920,23,'if_neg (by decide : (202:ℕ) ≠ 62)')):
    a=f"  simp only [run,runSlice,slots,{old},List.range_eq_range']"
    b=f"""  change ((List.range {slots}).map (fun j => a+{q}*j)).filter (pass {q}) =
    ((List.range' 0 {slots}).map (fun j => a+{q}*j)).filter (pass {q})
  rw [List.range_eq_range']"""
    assert s.count(a)==1
    s=s.replace(a,b)
f=P/'WiderRankWheel31310MultiV2.lean';b=s.encode();f.open('xb').write(b)
print(json.dumps(dict(scope='Only use definitional normalization of the two window sizes and give partition audit a stable public name.',
    oldSource=v['source'],newSource=[f.name,len(b),H(b)],previousDiagnosticSHA=ph,independentArithmeticAuditSHA=v['numericAuditSHA']),indent=2,sort_keys=True))
