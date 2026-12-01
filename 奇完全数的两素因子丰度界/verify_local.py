"""Pinned local audit, supervised by the shared public Lean runner; no shared writes."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone

sys.dont_write_bytecode = True
CASE = Path(__file__).resolve().parent
BATCH = CASE.parent.parent
FC = BATCH / '_manager/fc'
PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
LEAN_ROOT = Path('D:/elan/toolchains/leanprover--lean4---v4.33.1')
LEAN = LEAN_ROOT / 'bin/lean.exe'
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
OUT = CASE / 'verification'
OVERLAY = OUT / 'fc-oleans'
BASELINE = '--baseline' in sys.argv
SOURCE = CASE / ('Baseline.lean' if BASELINE else 'Proof.lean')
NAMES = ['PerfectNumbers.TwoPrimeFactors.abundancy_bound',
         'PerfectNumbers.TwoPrimeFactors.not_perfect']
GUARDS = '''
example : (type_of% @_root_.PerfectNumbers.odd_perfect_number_conjecture) =
    (∀ n : ℕ, Nat.Perfect n → Even n) := rfl
example : ∀ p q a b : ℕ, Nat.Prime p → Nat.Prime q → Odd p → Odd q →
    8 * (∑ d ∈ (p ^ a * q ^ b).divisors, d) < 15 * (p ^ a * q ^ b) :=
  @_root_.PerfectNumbers.TwoPrimeFactors.abundancy_bound
example : ∀ p q a b : ℕ, Nat.Prime p → Nat.Prime q → Odd p → Odd q →
    ¬ Nat.Perfect (p ^ a * q ^ b) :=
  @_root_.PerfectNumbers.TwoPrimeFactors.not_perfect
#print axioms PerfectNumbers.TwoPrimeFactors.abundancy_bound
#print axioms PerfectNumbers.TwoPrimeFactors.not_perfect
'''
if BASELINE:
    NAMES = [n.replace('TwoPrimeFactors.', 'TwoPrimeFactors.Baseline.') for n in NAMES]
    GUARDS = GUARDS.replace('TwoPrimeFactors.', 'TwoPrimeFactors.Baseline.')

def dump(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')

def main():
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    sys.stderr.reconfigure(encoding='utf-8', errors='replace')
    assert Path(sys.executable).resolve() == PYTHON.resolve()
    OUT.mkdir(exist_ok=True)
    payload = SOURCE.read_bytes()
    sha = hashlib.sha256(payload).hexdigest()
    if '--inside' not in sys.argv:
        source = payload.decode('utf-8')
        assert re.findall(r'^import (.*)$', source, re.M) == ['FormalConjectures.Wikipedia.PerfectNumbers']
        assert not re.search(r'\b(sorry|sorryAx|axiom|native_decide)\b', source)
        pin = subprocess.check_output(['git', '-C', str(FC), 'rev-parse', 'HEAD'], text=True).strip()
        assert pin == PIN
        subprocess.run(['git', '-C', str(FC), 'diff', '--exit-code', 'HEAD', '--',
                        'FormalConjectures/Wikipedia/PerfectNumbers.lean', 'lake-manifest.json'], check=True)
        paths = [OVERLAY, FC / '.lake/build/lib/lean', BATCH / '_manager2/util-overlay']
        paths += sorted(Path('D:/LeanShared/lefttosolve-v4.33.1/packages').glob('*/.lake/build/lib/lean'))
        env = os.environ | {'PYTHONUTF8': '1', 'PYTHONDONTWRITEBYTECODE': '1',
                           'LEAN_NUM_THREADS': '1', 'LEAN_SYSROOT': str(LEAN_ROOT),
                           'LEAN_PATH': os.pathsep.join(map(str, paths))}
        env['PATH'] = os.pathsep.join([str(LEAN_ROOT / 'bin'), str(LEAN_ROOT / 'lib/lean'), env['PATH']])
        sys.path.insert(0, str(BATCH / '_manager'))
        from lean_runner import compile_task
        log = OUT / f'runner-{sha[:12]}.log'
        command = [str(PYTHON), '-B', str(Path(__file__)), '--inside', sha]
        if BASELINE:
            command += ['--baseline']
        rc = compile_task(command,
                          CASE, log, env, 360, 5400, f'{CASE}:{sha}:{PIN}')
        if log.exists():
            print(log.read_text(encoding='utf-8', errors='replace'))
        return rc
    assert sha == sys.argv[sys.argv.index('--inside') + 1], 'Proof changed while queued'
    print(subprocess.check_output([str(LEAN), '--version'], text=True).strip(), flush=True)
    obj = OVERLAY / 'FormalConjectures/Wikipedia/PerfectNumbers.olean'
    if not obj.exists():
        obj.parent.mkdir(parents=True, exist_ok=True)
        with (OUT / 'parent-import.log').open('wb') as log:
            rc = subprocess.run([str(LEAN), f'--root={FC}', '-DautoImplicit=false',
                                 '-DrelaxedAutoImplicit=false', '-Dwarn.sorry=false',
                                 '-o', str(obj), str(FC / 'FormalConjectures/Wikipedia/PerfectNumbers.lean')],
                                stdout=log, stderr=subprocess.STDOUT, timeout=180).returncode
        if rc:
            print((OUT / 'parent-import.log').read_text(encoding='utf-8', errors='replace'))
            return rc
    audit = OUT / ('ExactAuditBaseline.lean' if BASELINE else 'ExactAudit.lean')
    audit.write_bytes(payload + GUARDS.encode('utf-8'))
    logpath = OUT / f'exact-{sha[:12]}.log'
    with logpath.open('wb') as log:
        rc = subprocess.run([str(LEAN), '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                             '-j1', str(audit)], stdout=log, stderr=subprocess.STDOUT, timeout=180).returncode
    text = logpath.read_text(encoding='utf-8', errors='replace')
    print(text, flush=True)
    axioms = {}
    for name in NAMES:
        m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[(.*?)\]", text, re.S)
        if m:
            axioms[name] = sorted(x.strip() for x in m[1].split(',') if x.strip())
    ok = rc == 0 and len(axioms) == len(NAMES) and all(
        set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
    result = {'verdict': 'accepted' if ok else 'rejected', 'exit_code': rc,
              'proof_sha256': sha, 'source': SOURCE.name, 'fc_pin': PIN, 'lean_version': '4.33.1',
              'original_import': 'FormalConjectures.Wikipedia.PerfectNumbers',
              'scope': 'Independent quantitative subtheorem; original parent conjecture not solved',
              'root_guards': GUARDS, 'axioms': axioms,
              'checked_at': datetime.now(timezone.utc).isoformat(), 'log': logpath.name}
    dump(OUT / f'verdict-{sha[:12]}.json', result)
    if ok:
        dump(OUT / ('baseline-verdict.json' if BASELINE else 'local-verdict.json'), result)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
