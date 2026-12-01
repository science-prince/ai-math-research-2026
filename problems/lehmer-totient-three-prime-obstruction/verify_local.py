"""Exact expanded target and axiom audit through the shared Lean mutex."""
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
ROOT = CASE.parents[1]
SHARED = ROOT / '_manager'
FC = SHARED / 'fc'
PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
LEANROOT = Path('D:/elan/toolchains/leanprover--lean4---v4.33.1')
PACKAGES = Path('D:/LeanShared/lefttosolve-v4.33.1/packages')
OUT = CASE / 'verification'
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
TARGET = 'LehmerTotient.ThreePrimeFactors.not_totient_dvd'
GUARD = '''example : ∀ (p q r : ℕ), Nat.Prime p → Nat.Prime q → Nat.Prime r →
    ¬ Nat.totient (p * q * r) ∣ p * q * r - 1 :=
  @_root_.LehmerTotient.ThreePrimeFactors.not_totient_dvd
#print axioms LehmerTotient.ThreePrimeFactors.not_totient_dvd
'''

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    assert Path(sys.executable).resolve() == PYTHON.resolve()
    OUT.mkdir(exist_ok=True)
    payload = (CASE / 'Proof.lean').read_bytes()
    assert not payload.startswith(b'\xef\xbb\xbf')
    assert not re.search(r'\b(sorry|sorryAx|axiom|native_decide)\b', payload.decode())
    if '--inside' not in sys.argv:
        assert subprocess.check_output(['git', '-C', str(FC), 'rev-parse', 'HEAD'], text=True).strip() == PIN
        env = os.environ.copy()
        env.update(LEAN_SYSROOT=str(LEANROOT), LEAN_NUM_THREADS='1', PYTHONUTF8='1', ELAN_HOME='D:/elan')
        env['PATH'] = os.pathsep.join([str(LEANROOT / 'bin'), str(LEANROOT / 'lib/lean'), env.get('PATH', '')])
        env['LEAN_PATH'] = os.pathsep.join(map(str, [OUT / 'oleans', ROOT / '_manager2/util-overlay',
            FC / '.lake/build/lib/lean', *[p / '.lake/build/lib/lean' for p in PACKAGES.iterdir() if p.is_dir()]]))
        sys.path.insert(0, str(SHARED))
        from lean_runner import compile_task
        attempt = datetime.now().strftime('%Y%m%d-%H%M%S')
        logfile = OUT / f'runner-{attempt}.log'
        rc = compile_task([str(PYTHON), '-X', 'utf8', '-B', str(Path(__file__).resolve()),
            '--inside', sha(payload), attempt], CASE, logfile, env, 600, 5400,
            dedupe_key=str(CASE) + sha(payload))
        print(logfile.read_text(encoding='utf-8')[-10000:] if logfile.exists() else 'No compile log yet.')
        return rc
    expected, attempt = sys.argv[-2:]
    assert sha(payload) == expected, 'Input changed while queued.'
    lean = LEANROOT / 'bin/lean.exe'
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    print(version, flush=True)
    rel = Path('FormalConjectures/Wikipedia/LehmerTotient.lean')
    original = FC / rel
    obj = (OUT / 'oleans' / rel).with_suffix('.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    if not obj.exists():
        with (OUT / 'original-module.log').open('w', encoding='utf-8') as log:
            rc = subprocess.run([str(lean), '-j1', f'--root={FC}', '-o', str(obj), str(original)],
                stdout=log, stderr=subprocess.STDOUT).returncode
        if rc:
            print((OUT / 'original-module.log').read_text(encoding='utf-8'))
            return rc
    guarded = OUT / f'Audit-{attempt}.lean'
    guarded.write_bytes(payload + b'\n' + GUARD.encode())
    logpath = OUT / f'lean-{attempt}.log'
    with logpath.open('w', encoding='utf-8') as log:
        rc = subprocess.run([str(lean), '-j1', '-DmaxHeartbeats=800000', str(guarded)],
            stdout=log, stderr=subprocess.STDOUT).returncode
    text = logpath.read_text(encoding='utf-8')
    print(text, flush=True)
    m = re.search(r"'" + re.escape(TARGET) + r"' depends on axioms: \[(.*?)\]", text, re.S)
    axioms = sorted(set(s.strip() for s in m[1].split(',') if s.strip())) if m else None
    passed = rc == 0 and axioms is not None and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
    passed = passed and payload == (CASE / 'Proof.lean').read_bytes()
    record = dict(verdict='accepted' if passed else 'rejected', exit_code=rc, proof_sha256=sha(payload),
        exact_target=TARGET, root_guard=GUARD, axioms=axioms, lean_version=version, fc_pin=PIN,
        original_import='FormalConjectures.Wikipedia.LehmerTotient',
        original_module_sha256=sha(original.read_bytes()),
        source_log=logpath.name, checked_at=datetime.now(timezone.utc).isoformat(),
        original_conjecture_solved=False, scope='independent complete subtheorem; original import and expanded root guard')
    (OUT / f'verdict-{attempt}.json').write_text(json.dumps(record, indent=2, ensure_ascii=False)+'\n', encoding='utf-8')
    (OUT / 'local-exact-verdict.json').write_text(json.dumps(record, indent=2, ensure_ascii=False)+'\n', encoding='utf-8')
    print(json.dumps(record, ensure_ascii=False), flush=True)
    return 0 if passed else 1

if __name__ == '__main__':
    sys.exit(main())
