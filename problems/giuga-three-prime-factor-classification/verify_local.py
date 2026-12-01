"""Verify the standalone exact theorem through the required shared Windows mutex."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

CASE = Path(__file__).resolve().parent
PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
RUNNER = CASE.parents[1] / '_manager/lean_runner.py'
PACKAGES = Path('D:/LeanShared/lefttosolve-v4.33.1/packages')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
TARGETS = ['AgohGiuga.ThreePrimeFactors.classification',
           'AgohGiuga.ThreePrimeFactors.product_eq_thirty']

def main():
    if Path(sys.executable).resolve() != PYTHON.resolve():
        raise RuntimeError(f'Use {PYTHON}')
    proof = CASE / 'proofs/Proof.lean'
    payload = proof.read_bytes()
    text = payload.decode('utf-8')
    if re.search(r'\b(sorry|sorryAx|axiom|native_decide|admit)\b', text):
        raise ValueError('Forbidden proof construct')
    if not text.startswith('/-') or '\nimport Mathlib\n' not in text:
        raise ValueError('Unexpected import')
    digest = hashlib.sha256(payload).hexdigest()
    stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    out = CASE / 'verification' / (stamp + '-' + digest[:12])
    out.mkdir(parents=True)
    snapshot = out / 'Proof.lean'
    snapshot.write_bytes(payload)
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join(str(p / '.lake/build/lib/lean') for p in PACKAGES.iterdir()
                                      if (p / '.lake/build/lib/lean').is_dir())
    cmd = [str(PYTHON), '-X', 'utf8', str(RUNNER), '--cwd', str(CASE),
           '--log', str(out / 'lean.log'), '--timeout', '300', '--wait-timeout', '5400',
           '--dedupe-key', 'giuga-three-prime-factor:' + digest, '--lean', '--',
           '-j1', '-M9000', '-DmaxHeartbeats=600000', '-DautoImplicit=false', str(snapshot)]
    (out / 'command.json').write_text(json.dumps(cmd, indent=2), encoding='utf-8')
    cp = subprocess.run(cmd, env=env)
    log = (out / 'lean.log').read_text(encoding='utf-8', errors='replace') if (out / 'lean.log').exists() else ''
    print(log)
    axioms = {}
    for target in TARGETS:
        m = re.search("'" + re.escape(target) + r"' depends on axioms: \[(.*?)\]", log, re.S)
        axioms[target] = sorted(s.strip() for s in m[1].split(',') if s.strip()) if m else None
    accepted = cp.returncode == 0 and all(a is not None and set(a) <= ALLOWED for a in axioms.values())
    accepted = accepted and payload == proof.read_bytes() and not re.search(r':\d+:\d+: error', log)
    receipt = dict(verdict='accepted' if accepted else 'rejected', exit_code=cp.returncode,
                   proof_sha256=digest, checked_at=datetime.now(timezone.utc).isoformat(),
                   toolchain='leanprover/lean4:v4.33.1',
                   mathlib_pin='0df444a360eaa60ab8c11dca51a86af692955474',
                   source_fc_pin='9097e2f90e66d2f6244209cb1c07f7120d17ec53',
                   scope='standalone independent subtheorem; exact expanded root guard',
                   imports=['Mathlib'], axioms=axioms, log=str((out / 'lean.log').relative_to(CASE)),
                   official_status='not_required_per_user')
    for path in [out / 'verdict.json', CASE / 'verification/local-verdict.json']:
        path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(receipt, ensure_ascii=False, indent=2))
    return 0 if accepted else 1

if __name__ == '__main__':
    raise SystemExit(main())
