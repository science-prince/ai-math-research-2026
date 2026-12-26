"""Change only Boolean theorem spelling; check that all arithmetic and statement bytes are unchanged."""
from pathlib import Path
from hashlib import sha256
import json
D=Path(__file__).resolve().parent
def H(z):return sha256(z).hexdigest()
def get(n,h):
    p=D/n;b=p.read_bytes();assert not p.is_symlink() and H(b)==h,p;return b
old='28f3f17a20686f0e9abfbe707a3fa0d8d5898e0102b7966508f4cb89e9b93f6f'
s=get('WiderRankWheel30428AdaptiveV1.lean',old).decode()
prev='af30a7634ffd3fc59164156f367187c5d42ab2c64f21a63e68d183e71f6273ca'
j=json.loads(get('n30428-v1.local.actual.json',prev))
assert j['exit']==1 and j['guard'] is None and not j['strictNewOriginalComparisonVerified'] and j['verifiedUniqueAfter']==13985
assert len(j['diagnostics'])==3 and 'Bool.and_eq_true.mpr' in j['diagnostics'][0] and 'Bool.and_eq_true.mp' in j['diagnostics'][2]
assert set(j['parsedAudits']['WiderRankWheel30428AdaptiveV1.budget_exact'])=={'propext'} and not j['parsedAudits']['WiderRankWheel30428AdaptiveV1.exactGap']
assert set(j['parsedAudits']['WiderRankWheel30428AdaptiveV1.candidate_count'])=={'propext'}
a=s.replace('WiderRankWheel30428AdaptiveV1','WiderRankWheel30428AdaptiveV2')
assert a.count('Bool.and_eq_true.mpr')==2 and a.count('Bool.and_eq_true.mp h')==1
a=a.replace('Bool.and_eq_true.mpr','Bool.and_eq_true_iff.mpr')
before="""private theorem passRange {q : ℕ} (h : pass q = true) : 1001 < q ∧ q < boundary :=
  of_decide_eq_true ((Bool.and_eq_true.mp h).1)"""
after="""private theorem passRange {q : ℕ} (h : pass q = true) : 1001 < q ∧ q < boundary := by
  unfold pass at h
  exact of_decide_eq_true ((Bool.and_eq_true_iff.mp h).1)"""
assert a.count(before)==1
a=a.replace(before,after)
q=D/'WiderRankWheel30428AdaptiveV2.lean'
bs=a.encode()
q.open('xb').write(bs)
print(json.dumps(dict(scope='Only replace nonexistent Bool.and_eq_true mp/mpr with Bool.and_eq_true_iff, and expose pass by unfolding; no mathematical or arithmetic changes.',
    oldSource=j['source'],newSource=[q.name,len(bs),H(bs)],previousDiagnosticSHA=prev,independentArithmeticAuditSHA=j['numericAuditSHA']),indent=2,sort_keys=True))
