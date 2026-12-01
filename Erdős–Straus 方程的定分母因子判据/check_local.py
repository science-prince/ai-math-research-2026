"""Build the original pinned import and audit this independent theorem under the shared mutex."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

sys.dont_write_bytecode = True
CASE = Path(__file__).resolve().parent
BATCH = CASE.parent.parent
FC = BATCH / '_manager/fc'
RUNNER = BATCH / '_manager/lean_runner.py'
PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
LEAN = Path('D:/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe')
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
OUT = CASE / 'verification'
OVERLAY = OUT / 'fc-oleans'
MOD = 'FormalConjectures.ErdosProblems.«242»'
TARGET = 'Erdos242.FixedDenominator.divisor_criterion'


def main():
    if Path(sys.executable).resolve() != PYTHON.resolve():
        raise RuntimeError('Use the selfcontrol Python environment')
    OUT.mkdir(exist_ok=True)
    payload = (CASE / 'Proof.lean').read_bytes()
    digest = hashlib.sha256(payload).hexdigest()
    if '--inside' not in sys.argv:
        if re.search(rb'\b(sorry|sorryAx|axiom|native_decide)\b', payload):
            raise RuntimeError('Forbidden proof token')
        env = os.environ.copy()
        paths = [OVERLAY, BATCH / '_manager2/util-overlay', FC / '.lake/build/lib/lean']
        paths += [p / '.lake/build/lib/lean' for p in Path('D:/LeanShared/lefttosolve-v4.33.1/packages').iterdir() if p.is_dir()]
        env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
        env['PYTHONUTF8'] = '1'
        args = [str(PYTHON), '-X', 'utf8', str(RUNNER), '--cwd', str(CASE), '--log',
                str(OUT / 'runner.log'), '--timeout', '300', '--wait-timeout', '5400',
                '--dedupe-key', str(CASE) + digest, '--', '+leanprover/lean4:v4.33.1',
                '-d', str(FC), 'env', str(PYTHON), '-X', 'utf8', '-B', str(Path(__file__).resolve()),
                '--inside', digest]
        return subprocess.call(args, env=env)
    if digest != sys.argv[-1]:
        raise RuntimeError('Proof changed while queued')
    actual_pin = subprocess.check_output(['git', '-C', str(FC), 'rev-parse', 'HEAD'], text=True).strip()
    if actual_pin != PIN:
        raise RuntimeError('Wrong source pin')
    # Lake env defines package locations; prepend our read-only reuse / own output paths.
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(OVERLAY), str(BATCH / '_manager2/util-overlay'),
                                      env.get('LEAN_PATH', '')])
    obj = OVERLAY / 'FormalConjectures/ErdosProblems/242.olean'
    obj.parent.mkdir(parents=True, exist_ok=True)
    if not obj.exists():
        with (OUT / 'import-242.log').open('wb') as stream:
            rc = subprocess.call([str(LEAN), f'--root={FC}', '-Dwarn.sorry=false', '-o', str(obj),
                                  str(FC / 'FormalConjectures/ErdosProblems/242.lean')], cwd=FC, env=env,
                                 stdout=stream, stderr=subprocess.STDOUT)
        if rc:
            print('Original import failed', rc)
            return rc
    guard = '''
example (n x : ℕ) (hn : 2 < n) (hx : 1 ≤ x) (hxn : n < 4 * x) :
    (∃ y z : ℕ, x < y ∧ y < z ∧ (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
    (∃ d : ℕ, 0 < d ∧ d < n * x ∧ d ∣ (n * x) ^ 2 ∧
      (4 * x - n) ∣ n * x + d ∧ (4 * x - n) ∣ n * x + (n * x) ^ 2 / d ∧
      (4 * x - n) * x < n * x + d) :=
  _root_.Erdos242.FixedDenominator.divisor_criterion n x hn hx hxn
#print axioms Erdos242.FixedDenominator.divisor_criterion
'''
    audit = OUT / 'ExactAudit.lean'
    audit.write_bytes(payload + guard.encode('utf-8'))
    logpath = OUT / f'lean-{digest[:12]}.log'
    with logpath.open('wb') as stream:
        rc = subprocess.call([str(LEAN), '-DautoImplicit=false', str(audit)], cwd=CASE, env=env,
                             stdout=stream, stderr=subprocess.STDOUT)
    log = logpath.read_text(encoding='utf-8', errors='replace')
    match = re.search(rf"'{re.escape(TARGET)}' depends on axioms: \[(.*?)\]", log, re.S)
    axioms = sorted(x.strip() for x in match[1].split(',') if x.strip()) if match else None
    ok = rc == 0 and axioms is not None and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
    record = dict(problem=TARGET, verdict='accepted' if ok else 'rejected', exit_code=rc,
                  proof_sha256=digest, fc_pin=PIN, lean_toolchain='leanprover/lean4:v4.33.1',
                  original_import=MOD, axioms=axioms, root_guard=guard, log=logpath.name,
                  checked_at=datetime.now(timezone.utc).isoformat(),
                  scope='Independent subtheorem exact expanded root guard; not the original open conjecture')
    (OUT / f'verdict-{digest[:12]}.json').write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    (OUT / 'local-exact-verdict.json').write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(log[-15000:])
    print(json.dumps(record, ensure_ascii=False, indent=2))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    raise SystemExit(main())
