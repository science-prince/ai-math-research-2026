"""Pinned, serialized local verification; shared dependency directories are read-only."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
DEFAULT_SHARED = Path('E:/我的文件（Vibe Coding）/AI4MATH/小题狂练/_manager')
PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
TARGET = 'CollatzConjecture.TwoOddCycle.classification'

def main():
    sys.stdout.reconfigure(encoding='utf-8', errors='replace')
    sys.stderr.reconfigure(encoding='utf-8', errors='replace')
    if Path(sys.executable).resolve() != PYTHON.resolve():
        raise RuntimeError('Use the configured selfcontrol Python environment')
    parser = argparse.ArgumentParser()
    parser.add_argument('--label', required=True)
    parser.add_argument('--shared', type=Path, default=DEFAULT_SHARED)
    parser.add_argument('--reuse-verified', action='store_true')
    args = parser.parse_args()
    if not re.fullmatch(r'[a-zA-Z0-9-]+', args.label):
        raise ValueError('Invalid label')
    shared = args.shared.resolve(strict=True)
    fc = shared / 'fc'
    util = shared.parent / '_manager2' / 'util-overlay'
    runner = shared / 'lean_runner.py'
    out = HERE / 'verification'
    out.mkdir(exist_ok=True)
    overlay = out / 'fc-oleans'
    pin = subprocess.check_output(['git', '-C', str(fc), 'rev-parse', 'HEAD'], text=True).strip()
    if pin != PIN:
        raise RuntimeError('Wrong Formal Conjectures pin')
    packages = Path('D:/LeanShared/lefttosolve-v4.33.1/packages')
    paths = [overlay, util, fc / '.lake/build/lib/lean']
    paths += [p / '.lake/build/lib/lean' for p in packages.iterdir() if p.is_dir()]
    env = os.environ | {'LEAN_PATH': os.pathsep.join(map(str, paths)), 'PYTHONUTF8': '1'}

    def run(label, lean_args, digest):
        command = [str(PYTHON), '-B', str(runner), '--cwd', str(HERE),
                   '--log', str(out / (label + '.log')), '--timeout', '240',
                   '--wait-timeout', '1800', '--dedupe-key', str(HERE) + ':' + digest,
                   '--lean', '--', '-j1', *lean_args]
        return subprocess.run(command, env=env).returncode

    rel = Path('FormalConjectures/Wikipedia/CollatzConjecture')
    source = fc / rel.with_suffix('.lean')
    obj = overlay / rel.with_suffix('.olean')
    if not obj.is_file():
        obj.parent.mkdir(parents=True, exist_ok=True)
        rc = run('parent-import', [f'--root={fc}', '-Dwarn.sorry=false', '-o', str(obj), str(source)],
                 hashlib.sha256(source.read_bytes()).hexdigest())
        if rc:
            return rc
    proof = (HERE / 'Proof.lean').read_bytes()
    digest = hashlib.sha256(proof).hexdigest()
    if proof.startswith(b'\xef\xbb\xbf'):
        raise RuntimeError('BOM in Lean source')
    if re.search(rb'\b(sorry|sorryAx|axiom|native_decide)\b', proof):
        raise RuntimeError('Disallowed proof token')
    previous_path = out / (args.label + '-verdict.json')
    if args.reuse_verified and previous_path.is_file():
        previous = json.loads(previous_path.read_text(encoding='utf-8'))
        if (previous.get('verdict') == 'accepted' and previous.get('exit_code') == 0
                and previous.get('proof_sha256') == digest and previous.get('fc_pin') == pin
                and previous.get('target') == TARGET and isinstance(previous.get('axioms'), list)
                and set(previous['axioms']) <= ALLOWED):
            old_audit = out / (args.label + '.lean')
            if hashlib.sha256(old_audit.read_bytes()).hexdigest() != previous['guarded_source_sha256']:
                raise RuntimeError('Previously verified audit source changed')
            print('Reused the unchanged accepted kernel receipt; no new Lean job was queued.')
            print(json.dumps(previous, indent=2))
            print((out / previous['log']).read_text(encoding='utf-8'))
            return 0
    guard = '''
-- Check the original parent name is still available, without using its unproved theorem.
#check @_root_.CollatzConjecture.collatz_conjecture

-- Fully expanded independent target, using the root namespace.
example {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    (3 * m + 1 = 2 ^ a * n ∧ 3 * n + 1 = 2 ^ b * m) ↔
      m = 1 ∧ n = 1 ∧ a = 2 ∧ b = 2 :=
  @_root_.CollatzConjecture.TwoOddCycle.classification m n a b hm hn ha hb
#print axioms CollatzConjecture.TwoOddCycle.classification
'''
    audit = out / (args.label + '.lean')
    audit.write_bytes(proof + guard.encode('utf-8'))
    rc = run(args.label, ['-DautoImplicit=false', '-DrelaxedAutoImplicit=false', str(audit)], digest)
    log = (out / (args.label + '.log')).read_text(encoding='utf-8', errors='replace')
    match = re.search(r"'" + re.escape(TARGET) + r"' depends on axioms: \[(.*?)\]", log, re.S)
    axioms = sorted(x.strip() for x in match.group(1).split(',') if x.strip()) if match else None
    if match is None and f"'{TARGET}' does not depend on any axioms" in log:
        axioms = []
    accepted = rc == 0 and axioms is not None and set(axioms) <= ALLOWED
    if proof != (HERE / 'Proof.lean').read_bytes():
        raise RuntimeError('Proof changed during verification')
    result = {'verdict': 'accepted' if accepted else 'rejected', 'exit_code': rc,
              'target': TARGET, 'scope': 'independent subtheorem; original import; expanded root guard',
              'parent_conjecture_proved': False, 'proof_sha256': digest,
              'fc_pin': PIN, 'toolchain': 'leanprover/lean4:v4.33.1', 'axioms': axioms,
              'checked_at': datetime.now(timezone.utc).isoformat(),
              'guarded_source_sha256': hashlib.sha256(audit.read_bytes()).hexdigest(),
              'log': args.label + '.log'}
    (out / (args.label + '-verdict.json')).write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(result, indent=2))
    print(log[-5000:])
    return 0 if accepted else 1

if __name__ == '__main__':
    sys.exit(main())
