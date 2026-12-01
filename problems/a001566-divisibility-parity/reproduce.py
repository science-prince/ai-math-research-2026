"""Recheck this package on Windows, reusing the pinned read-only Mathlib cache."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
assert Path(sys.executable).resolve() == PYTHON.resolve()
sys.stdout.reconfigure(encoding='utf-8', errors='replace')
PACKAGE = Path(__file__).resolve().parent
CACHE = Path(os.environ.get('A001566_PACKAGES', 'D:/LeanShared/lefttosolve-v4.33.1/packages'))
MATHLIB_PIN = '0df444a360eaa60ab8c11dca51a86af692955474'

def main():
    pin = subprocess.check_output(['git', '-C', str(CACHE / 'mathlib'), 'rev-parse', 'HEAD'], text=True).strip()
    assert pin == MATHLIB_PIN, f'Wrong Mathlib pin: {pin}'
    build = PACKAGE / '.verify'
    build.mkdir(exist_ok=True)
    roots = [build, *sorted(CACHE.glob('*/.lake/build/lib/lean'))]
    env = os.environ | {'LEAN_PATH': os.pathsep.join(str(p) for p in roots), 'ELAN_HOME': 'D:/elan'}
    modules = ['OMAStatements/S_oeis_a001566', 'OMAReductions/R_oeis_a001566_R1', 'Proof', 'Audit']
    logs = []
    for module in modules:
        obj = build / (module + '.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        log = build / (module.replace('/', '-') + '.log')
        command = [str(PYTHON), '-X', 'utf8', str(PACKAGE / '_support/lean_runner.py'), '--lean',
                   '--cwd', str(PACKAGE), '--log', str(log), '--timeout', '180',
                   '--dedupe-key', 'a001566-package:' + module, '--', '--root=' + str(PACKAGE),
                   '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-o', str(obj),
                   str(PACKAGE / (module + '.lean'))]
        rc = subprocess.run(command, env=env).returncode
        logs.append(log)
        if rc:
            print(log.read_text(encoding='utf-8', errors='replace') if log.exists() else 'No Lean log')
            return rc
    log = logs[-1].read_text(encoding='utf-8', errors='replace')
    declarations = ['OMA.solution', 'A001566DivisibilityParity.term_residues',
                    'A001566DivisibilityParity.quotient_residues', 'A001566DivisibilityParity.divides_iff']
    axioms = {}
    for name in declarations:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[(.*?)\]", log, re.S)
        assert match, f'Missing axiom audit for {name}'
        axioms[name] = sorted({a.strip() for a in match[1].split(',') if a.strip()})
        assert set(axioms[name]) <= {'propext', 'Quot.sound', 'Classical.choice'}, axioms[name]
    proof_hash = hashlib.sha256((PACKAGE / 'Proof.lean').read_bytes()).hexdigest()
    record = {'verdict': 'accepted', 'proof_sha256': proof_hash, 'axioms': axioms,
              'mathlib_pin': pin, 'scope': 'local reproduction, not official platform acceptance'}
    (build / 'verdict.json').write_text(json.dumps(record, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(record, indent=2))
    return 0

if __name__ == '__main__':
    sys.exit(main())
