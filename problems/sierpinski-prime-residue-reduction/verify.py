"""Pinned original-import verification; all heavy work uses the shared runner."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
CASE = Path(__file__).resolve().parent
SHARED = CASE.parent.parent / '_manager'
FC = SHARED / 'fc'
PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
LEAN_ROOT = Path('D:/elan/toolchains/leanprover--lean4---v4.33.1')
LEAN = LEAN_ROOT / 'bin/lean.exe'
PACKAGES = Path('D:/LeanShared/lefttosolve-v4.33.1/packages')
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MODULE = 'FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture'
NS = 'SierpinskiEgyptianFractionConjecture.PrimeReduction'
NAMES = ['mul_closed', 'of_dvd', 'family_five_three', 'family_five_four',
         'family_ten_seven', 'family_twenty_eleven', 'prime_nonexceptional',
         'counterexample_prime_factors', 'mod_twenty']
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
GUARD = '''
example :
    (type_of% @_root_.SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
    (∀ p : ℕ, p.Prime → p % 20 = 1 →
      _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition p) := by
  constructor
  · intro h p hp _
    exact h hp.two_le
  · intro h n hn
    exact _root_.SierpinskiEgyptianFractionConjecture.PrimeReduction.mod_twenty.mpr h n hn
example :
    (∀ n : ℕ, 2 ≤ n → _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition n) ↔
    (∀ p : ℕ, p.Prime → p % 20 = 1 →
      _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition p) :=
  _root_.SierpinskiEgyptianFractionConjecture.PrimeReduction.mod_twenty
example {n : ℕ} (hn : 2 ≤ n)
    (hbad : ¬ _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition n) :
    ∀ p : ℕ, p.Prime → p ∣ n → p % 20 = 1 :=
  _root_.SierpinskiEgyptianFractionConjecture.PrimeReduction.counterexample_prime_factors hn hbad
'''

def dump(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')

def main():
    if Path(sys.executable).resolve() != PYTHON.resolve():
        raise RuntimeError('Use the selfcontrol Python environment.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--inside', action='store_true')
    parser.add_argument('--attempt')
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    source = CASE / ('Baseline.lean' if args.baseline else 'Proof.lean')
    names = (['decomposition_of_identity', 'class_five_three', 'class_five_four',
              'class_ten_seven', 'class_fifteen_eleven', 'class_twenty_eleven',
              'prime_outside_one_mod_sixty', 'scale_decomposition', 'of_dvd',
              'prime_nonexceptional', 'counterexample_prime_factors', 'mod_twenty']
             if args.baseline else NAMES)
    payload = source.read_bytes()
    sha = hashlib.sha256(payload).hexdigest()
    if re.search(r'\b(sorry|sorryAx|axiom|native_decide)\b',
                 re.sub(r'/\-.*?\-/', '', payload.decode(), flags=re.S)):
        raise RuntimeError('Forbidden source construct.')
    pin = subprocess.check_output(['git', '-C', str(FC), 'rev-parse', 'HEAD'], text=True).strip()
    if pin != PIN:
        raise RuntimeError('Incorrect formal-conjectures pin.')
    overlay = CASE / 'verification/fc-oleans'
    overlay.mkdir(parents=True, exist_ok=True)
    util = CASE.parent.parent / '_manager2/util-overlay'
    shared_out = FC / '.lake/build/lib/lean'
    paths = [overlay, util, shared_out] + [p / '.lake/build/lib/lean' for p in PACKAGES.iterdir() if p.is_dir()]
    env = os.environ | {'LEAN_PATH': os.pathsep.join(map(str, paths)),
        'LEAN_SYSROOT': str(LEAN_ROOT), 'LEAN_NUM_THREADS': '1', 'PYTHONUTF8': '1'}
    env['PATH'] = os.pathsep.join([str(LEAN_ROOT/'bin'), str(LEAN_ROOT/'lib/lean'), env.get('PATH', '')])
    if not args.inside:
        attempt = CASE / 'verification' / (datetime.now().strftime('%Y%m%d-%H%M%S-') + sha[:12])
        attempt.mkdir()
        (attempt / 'Proof.lean').write_bytes(payload)
        sys.path.insert(0, str(SHARED))
        from lean_runner import compile_task
        return compile_task([str(PYTHON), '-X', 'utf8', '-B', str(Path(__file__).resolve()),
            '--inside', '--attempt', str(attempt)] + (['--baseline'] if args.baseline else []), CASE, attempt/'runner.log', env,
            timeout=240, wait_timeout=5400, dedupe_key=str(CASE)+sha)
    attempt = Path(args.attempt)
    if (attempt / 'Proof.lean').read_bytes() != payload:
        raise RuntimeError('Proof changed while queued.')
    def run(label, command):
        with (attempt / label).open('w', encoding='utf-8') as out:
            try:
                return subprocess.run(command, cwd=CASE, env=env, stdout=out,
                    stderr=subprocess.STDOUT, timeout=180).returncode
            except subprocess.TimeoutExpired:
                out.write('\nLOCAL PROCESS TIMEOUT AFTER 180 SECONDS\n')
                return 124
    def build(module):
        rel = Path(*[x.strip('«»') for x in module.split('.')])
        obj = rel.with_suffix('.olean')
        if any((p / obj).is_file() for p in paths):
            return 0
        if not module.startswith(('FormalConjectures.', 'FormalConjecturesUtil.', 'FormalConjecturesForMathlib.')):
            raise RuntimeError('Missing shared dependency: '+module)
        src = FC / rel.with_suffix('.lean')
        for dep in re.findall(r'(?m)^(?:(?:public|meta|private)\s+)*import\s+(\S+)', src.read_text(encoding='utf-8')):
            if build(dep):
                return 1
        target = overlay / obj
        target.parent.mkdir(parents=True, exist_ok=True)
        return run('import-'+rel.name+'.log', [str(LEAN), '--root='+str(FC), '-Dwarn.sorry=false', '-o', str(target), str(src)])
    if build(MODULE):
        return 1
    run('lean-version.txt', [str(LEAN), '--version'])
    audit = attempt / 'Audit.lean'
    audit.write_bytes(payload + (GUARD + '\n'.join('#print axioms '+NS+'.'+n for n in names)+'\n').encode())
    result = run('lean.log', [str(LEAN), '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', str(audit)])
    log = (attempt/'lean.log').read_text(encoding='utf-8')
    axioms = {}
    for name in names:
        full = NS+'.'+name
        match = re.search("'"+re.escape(full)+r"' depends on axioms: \[(.*?)\]", log, re.S)
        axioms[full] = sorted(x.strip() for x in match[1].split(',') if x.strip()) if match else None
    accepted = result == 0 and all(x is not None and set(x) <= ALLOWED for x in axioms.values())
    verdict = {'verdict': 'accepted' if accepted else 'rejected', 'exit_code': result,
        'proof_sha256': sha, 'fc_pin': pin, 'toolchain': 'leanprover/lean4:v4.33.1',
        'import': MODULE, 'root_guards': GUARD, 'axioms': axioms,
        'checked_at': datetime.now(timezone.utc).isoformat(), 'attempt': str(attempt),
        'scope': 'Independent subtheorem; original parent conjecture is not claimed.',
        'source': source.name}
    dump(attempt/'verdict.json', verdict)
    dump(CASE/('verification/baseline-verdict.json' if args.baseline else 'verification/local-verdict.json'), verdict)
    print(log)
    print(json.dumps(verdict, ensure_ascii=False))
    return 0 if accepted else 1

if __name__ == '__main__':
    sys.exit(main())
