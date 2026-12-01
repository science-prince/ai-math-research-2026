"""Exact local check; all Lean processes go through the shared public runner."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
SHARED = ROOT.parent / '_manager'
FC = SHARED / 'fc'
PY = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
assert Path(sys.executable).resolve() == PY.resolve()
sys.stdout.reconfigure(encoding='utf-8')
payload = (ROOT / 'Proof.lean').read_bytes()
sha = hashlib.sha256(payload).hexdigest()
assert not re.search(rb'\b(sorry|sorryAx|axiom|native_decide)\b', payload)
baseline_payload = (ROOT / 'Baseline.lean').read_bytes()
baseline_sha = hashlib.sha256(baseline_payload).hexdigest()
assert not re.search(rb'\b(sorry|sorryAx|axiom|native_decide)\b', baseline_payload)
pin = subprocess.check_output(['git', '-C', str(FC), 'rev-parse', 'HEAD'], text=True).strip()
assert pin == PIN
subprocess.run(['git', '-C', str(FC), 'diff', '--exit-code', 'HEAD', '--',
                'FormalConjectures/Wikipedia/DiophantineTuple.lean',
                'FormalConjecturesUtil', 'FormalConjecturesUtil.lean',
                'lean-toolchain', 'lake-manifest.json'], check=True)
stamp = datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S')
out = ROOT / 'verification' / (stamp + '-' + sha[:10])
out.mkdir(parents=True, exist_ok=True)
overlay = ROOT / 'verification' / 'fc-oleans'
overlay.mkdir(exist_ok=True)
paths = [overlay, ROOT.parent / '_manager2/util-overlay', FC / '.lake/build/lib/lean']
paths += [p / '.lake/build/lib/lean' for p in Path('D:/LeanShared/lefttosolve-v4.33.1/packages').iterdir() if p.is_dir()]
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
env['PYTHONUTF8'] = '1'
runner = SHARED / 'lean_runner.py'

def lean(log, args, key):
    cmd = [str(PY), '-B', str(runner), '--lean', '--cwd', str(ROOT),
           '--log', str(out / log), '--timeout', '600', '--wait-timeout', '5400',
           '--dedupe-key', key, '--', '-j1', *args]
    return subprocess.run(cmd, env=env).returncode

module = 'FormalConjectures.Wikipedia.DiophantineTuple'
obj = overlay / 'FormalConjectures/Wikipedia/DiophantineTuple.olean'
source = FC / 'FormalConjectures/Wikipedia/DiophantineTuple.lean'
if not obj.is_file():
    obj.parent.mkdir(parents=True, exist_ok=True)
    rc = lean('import.log', [f'--root={FC}', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
              '-Dwarn.sorry=false', '-o', str(obj), str(source)], str(ROOT) + ':import:' + PIN)
    if rc:
        print((out / 'import.log').read_text(encoding='utf-8'))
        sys.exit(rc)

names = ['plus_square', 'minus_square', 'classification', 'branch_certificates',
         'regularExtension_four_tuple']
guard = '''
-- Parent type is checked without using the open conjecture as a proof.
example : (type_of% @_root_.DiophantineTuple.hasUniqueExtension_of_forall) =
    _root_.DiophantineTuple.HasUniqueExtensionOfForall := rfl

example (a b c r s t d : ℤ)
    (hr : r ^ 2 = a * b + 1) (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    (a + b - c - d) ^ 2 = 4 * (a * b + 1) * (c * d + 1) ↔
      d = a + b + c + 2 * a * b * c + 2 * r * s * t ∨
      d = a + b + c + 2 * a * b * c - 2 * r * s * t :=
  _root_.DiophantineTuple.RegularCompletion.classification a b c r s t d hr hs ht

example : ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple {a, b, c} →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple
      {a, b, c, _root_.DiophantineTuple.regularExtension a b c} ∧
    ({a, b, c, _root_.DiophantineTuple.regularExtension a b c} : Finset ℕ).card = 4 ∧
    max a (max b c) < _root_.DiophantineTuple.regularExtension a b c :=
  _root_.DiophantineTuple.RegularCompletion.regularExtension_four_tuple
'''
baseline_guard = guard[guard.index('example : ∀ a b c : ℕ,'):].replace(
    'RegularCompletion.regularExtension_four_tuple', 'RegularCompletionBaseline.regularExtension_four_tuple')
guard += baseline_guard
guard += '''
-- Exact unfolded H1 proposed in upstream PR147956; no assumption from that PR is used.
example : ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple {a, b, c} →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple
      {a, b, c, _root_.DiophantineTuple.regularExtension a b c} ∧
    max a (max b c) < _root_.DiophantineTuple.regularExtension a b c := by
  intro a b c hc ht
  obtain ⟨hfour, _, hmax⟩ :=
    _root_.DiophantineTuple.RegularCompletion.regularExtension_four_tuple a b c hc ht
  exact ⟨hfour, hmax⟩
'''
full_names = ['DiophantineTuple.RegularCompletion.' + n for n in names]
full_names += ['DiophantineTuple.RegularCompletionBaseline.regularExtension_four_tuple']
guard += '\n'.join('#print axioms ' + n for n in full_names) + '\n'
(out / 'Proof.lean').write_bytes(payload)
(out / 'Baseline.lean').write_bytes(baseline_payload)
baseline_body, removed = re.subn(
    rb'^import FormalConjectures\.Wikipedia\.DiophantineTuple\r?\n',
    b'', baseline_payload, count=1)
assert removed == 1
assert not re.search(rb'(?m)^import ', baseline_body)
(out / 'Exact.lean').write_bytes(payload + b'\n' + baseline_body + guard.encode('utf-8'))
(ROOT / 'Audit.lean').write_text('import Proof\nimport Baseline\n' + guard, encoding='utf-8')
rc = lean('exact.log', [str(out / 'Exact.lean')], str(ROOT) + ':exact:' + sha + ':' + baseline_sha)
log = (out / 'exact.log').read_text(encoding='utf-8')
axioms = {}
for full in full_names:
    m = re.search("'" + re.escape(full) + r"' depends on axioms: \[(.*?)\]", log, re.S)
    axioms[full] = sorted(s.strip() for s in m[1].split(',') if s.strip()) if m else ([] if "'" + full + "' does not depend on any axioms" in log else None)
ok = (rc == 0 and all(a is not None and set(a) <= ALLOWED for a in axioms.values())
      and not re.search(r':\d+:\d+: error', log)
      and (ROOT / 'Proof.lean').read_bytes() == payload
      and (ROOT / 'Baseline.lean').read_bytes() == baseline_payload)
record = dict(verdict='accepted' if ok else 'rejected', exit_code=rc,
              proof_sha256=sha, baseline_sha256=baseline_sha, fc_pin=pin,
              lean_toolchain='leanprover/lean4:v4.33.1',
              original_import=module, expanded_root_guard=True, parent_type_only=True,
              axioms=axioms, checked_at=datetime.now(timezone.utc).isoformat(),
              log=str(out / 'exact.log'), source_snapshot=str(out / 'Proof.lean'),
              exact_file_sha256=hashlib.sha256((out / 'Exact.lean').read_bytes()).hexdigest())
if ok:
    comparison = json.loads((ROOT / 'verification/length-comparison-draft.json').read_text(encoding='utf-8'))
    comparison.update(baseline_locally_verified=True, candidate_locally_verified=True,
                      proof_sha256=sha, baseline_sha256=baseline_sha, log=record['log'])
    (ROOT / 'verification/length-comparison.json').write_text(json.dumps(comparison, indent=2)+'\n', encoding='utf-8')
(out / 'verdict.json').write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
(ROOT / 'verification/latest-verdict.json').write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
print(log)
print(json.dumps(record, ensure_ascii=False, indent=2))
sys.exit(0 if ok else 1)
