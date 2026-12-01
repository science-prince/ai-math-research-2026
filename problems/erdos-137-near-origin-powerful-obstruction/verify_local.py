"""Pinned, read-only-cache verification, always through the shared compiler mutex."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone

CASE = Path(__file__).resolve().parent
GROUP = CASE.parent.parent
FC = GROUP / '_manager/fc'
RUNNER = GROUP / '_manager/lean_runner.py'
PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
OUT = CASE / 'verification'
OVERLAY = OUT / 'fc-oleans'
UTIL = GROUP / '_manager2/util-overlay'
PACKAGES = Path('D:/LeanShared/lefttosolve-v4.33.1/packages')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
NAMES = ['prime_multiplicity_one', 'not_powerful', 'offset_gt_length',
         'problem_iff_far_from_origin']

def run_lean(label, args, timeout=240):
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, [OVERLAY, UTIL,
        FC / '.lake/build/lib/lean', *[p / '.lake/build/lib/lean' for p in PACKAGES.iterdir()
                                     if (p / '.lake/build/lib/lean').is_dir()]]))
    command = [str(PYTHON), '-X', 'utf8', str(RUNNER), '--cwd', str(CASE),
        '--log', str(OUT / f'{label}.log'), '--timeout', str(timeout),
        '--wait-timeout', '5400', '--dedupe-key', f'{CASE}:{label}:{digest}',
        '--lean', '--', '-j1', '-M12000', *args]
    return subprocess.run(command, env=env).returncode

if Path(sys.executable).resolve() != PYTHON.resolve():
    raise RuntimeError('Use the selfcontrol Anaconda Python environment.')
sys.stdout.reconfigure(encoding='utf-8')
OUT.mkdir(exist_ok=True)
payload = (CASE / 'Proof.lean').read_bytes()
digest = hashlib.sha256(payload).hexdigest()
if re.search(rb'\b(sorry|sorryAx|axiom|native_decide|admit)\b', payload):
    raise RuntimeError('Forbidden proof token.')
pin = subprocess.check_output(['git', '-C', str(FC), 'rev-parse', 'HEAD'], text=True).strip()
assert pin == PIN
subprocess.run(['git', '-C', str(FC), 'diff', '--exit-code', 'HEAD', '--',
    'FormalConjectures/ErdosProblems/137.lean', 'FormalConjecturesUtil.lean',
    'FormalConjecturesForMathlib', 'lean-toolchain', 'lake-manifest.json'], check=True)
module_path = Path('FormalConjectures/ErdosProblems/137')
obj = (OVERLAY / module_path).with_suffix('.olean')
if not obj.is_file():
    obj.parent.mkdir(parents=True, exist_ok=True)
    rc = run_lean('import-137', [f'--root={FC}', '-DautoImplicit=false',
        '-DrelaxedAutoImplicit=false', '-Dwarn.sorry=false', '-o', str(obj),
        str((FC / module_path).with_suffix('.lean'))])
    if rc:
        sys.exit(rc)
guards = '''
example (n k : ℕ) (hk : 2 ≤ k) (hnk : n ≤ k) :
    ∃ p : ℕ, p.Prime ∧ (n + k) / 2 < p ∧ p ≤ n + k ∧
      (∏ x ∈ Finset.Ioc n (n + k), x).factorization p = 1 :=
  _root_.Erdos137.NearOrigin.prime_multiplicity_one n k hk hnk
example : (type_of% @_root_.Erdos137.erdos_137) ↔
    ∃ k ≥ 3, ∃ n > k, (∏ x ∈ Finset.Ioc n (n + k), x).Powerful :=
  _root_.Erdos137.NearOrigin.problem_iff_far_from_origin
'''
guarded = OUT / 'OriginalImport.lean'
guarded.write_bytes(payload + guards.encode() + ''.join(
    f'\n#print axioms Erdos137.NearOrigin.{name}\n' for name in NAMES).encode())
rc = run_lean('original-import', ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
    str(guarded)])
log = (OUT / 'original-import.log').read_text(encoding='utf-8', errors='replace')
audits = {}
for name in NAMES:
    target = f'Erdos137.NearOrigin.{name}'
    match = re.search(rf"'{re.escape(target)}' depends on axioms: \[(.*?)\]", log, re.S)
    audits[target] = sorted({x.strip() for x in match[1].split(',') if x.strip()}) if match else None
ok = rc == 0 and all(v is not None and set(v) <= ALLOWED for v in audits.values())
ok = ok and (CASE / 'Proof.lean').read_bytes() == payload
verdict = {'scope': 'independent subtheorem, original import, explicit root guards; not the main conjecture',
    'problem_id': 'Erdos137.NearOrigin.prime_multiplicity_one',
    'verdict': 'accepted' if ok else 'rejected', 'exit_code': rc,
    'proof_sha256': digest, 'fc_pin': PIN, 'lean_toolchain': 'leanprover/lean4:v4.33.1',
    'original_module': 'FormalConjectures.ErdosProblems.«137»',
    'axioms_by_theorem': audits, 'checked_at': datetime.now(timezone.utc).isoformat()}
(OUT / 'local-exact-verdict.json').write_text(json.dumps(verdict, indent=2) + '\n', encoding='utf-8')
print(log)
print(json.dumps(verdict, indent=2))
sys.exit(0 if ok else 1)
