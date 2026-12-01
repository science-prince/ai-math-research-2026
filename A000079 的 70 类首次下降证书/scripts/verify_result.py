"""Record local verification without representing it as an upstream CI verdict."""
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent.parent
proof = root / 'proofs/oeis-a000079.R1.H4.R1.H1.lean'
audit_file = root / 'verification/SubmissionAudit.lean'
record = json.loads((root / 'verification/SubmissionAudit.json').read_text(encoding='utf-8-sig'))
log = (root / 'verification/SubmissionAudit.log').read_text(encoding='utf-8')
lint = json.loads((root / 'verification/lint.json').read_text(encoding='utf-8-sig'))
sha256 = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert record['exit_code'] == 0, record
assert record['sha256'] == sha256(audit_file)
assert audit_file.read_text(encoding='utf-8').startswith(proof.read_text(encoding='utf-8'))
assert lint['ok'] is True and lint['target'] == 'OMA.R_oeis_a000079_R1_H4_R1.H1'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
names = re.findall(r'^#print axioms (\S+)$', audit_file.read_text(encoding='utf-8'), re.M)
axioms = {}
for name in names:
    match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
    if match:
        used = [a.strip() for a in match.group(1).split(',') if a.strip()]
    else:
        assert f"'{name}' does not depend on any axioms" in log, f'Missing audit: {name}'
        used = []
    assert set(used) <= allowed, (name, used)
    axioms[name] = used
libraries = [
    ('statements/oeis-a000079.lean', 'OMAStatements/S_oeis_a000079.lean'),
    ('reductions/oeis-a000079.R1.lean', 'OMAReductions/R_oeis_a000079_R1.lean'),
    ('reductions/oeis-a000079.R1.H4.R1.lean', 'OMAReductions/R_oeis_a000079_R1_H4_R1.lean'),
]
dependencies = []
for source, staged in libraries:
    original = root / 'upstream' / source
    local = root / 'libsrc' / staged
    assert original.read_bytes() == local.read_bytes(), source
    metadata = json.loads((root / 'verification' / (Path(staged).stem + '.json')).read_text(encoding='utf-8-sig'))
    assert metadata['exit_code'] == 0 and metadata['sha256'] == sha256(local), staged
    dependencies.append({'file': source, 'sha256': sha256(local)})
result = {
    'status': 'locally_verified',
    'not_an_official_upstream_verdict': True,
    'problem': lint['problem'],
    'target': lint['target'],
    'proof_sha256': sha256(proof),
    'lint': lint,
    'lean': record,
    'axioms': axioms,
    'dependencies': dependencies,
    'stronger_results': [
        'exact affine trace for every natural family parameter',
        'exact first descent on all 70 residue classes',
        'least uniform bound is 21 ordinary hailstone steps',
        '8192*T^k(n) <= 6561*n + 10433 at the first descent',
        '10433 is the least nonnegative additive constant for those first descents',
    ],
}
(root / 'verification/local-verdict.json').write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
print(json.dumps({'status': result['status'], 'proof_sha256': result['proof_sha256'], 'audited_theorems': len(axioms)}))
