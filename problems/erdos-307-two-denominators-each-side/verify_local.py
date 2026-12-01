"""Compile the original import and exact registered subtheorem under the shared mutex."""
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
ROOT = Path(os.environ.get('AI4MATH_SHARED_ROOT', str(CASE.parent)))
FC = ROOT / '_manager/fc'
OUT = CASE / 'verification'
PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
LEANROOT = Path('D:/elan/toolchains/leanprover--lean4---v4.33.1')
PACKAGES = Path('D:/LeanShared/lefttosolve-v4.33.1/packages')
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
TARGET = 'OMA.Erdos307_two_denominators_each_side'
AUDITED = ['OMA.reciprocal_pair_le_five_sixths',
           'OMA.reciprocal_sum_le_five_sixths_of_card_eq_two',
           'OMA.two_denominator_product_bound', TARGET]
GUARD = '''
example : ∀ P Q : Finset ℕ, 0 ∉ P ∩ Q → 1 ∉ P ∪ Q →
    P.card = 2 → Q.card = 2 → Set.Pairwise (↑P : Set ℕ) Nat.Coprime →
    Set.Pairwise (↑Q : Set ℕ) Nat.Coprime →
    (1 : ℚ) ≠ (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) :=
  @_root_.OMA.Erdos307_two_denominators_each_side

-- Check the original parent type without using its unproved declaration as a proof.
example : (type_of% @_root_.Erdos307.erdos_307.variants.coprime_one_notMem) =
    (∃ P Q : Finset ℕ, 0 ∉ P ∩ Q ∧ 1 ∉ P ∪ Q ∧
      1 < P.card ∧ 1 < Q.card ∧ Set.Pairwise (↑P : Set ℕ) Nat.Coprime ∧
      Set.Pairwise (↑Q : Set ℕ) Nat.Coprime ∧
      (1 : ℚ) = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) := rfl
''' + ''.join('#print axioms ' + name + '\n' for name in AUDITED)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def save(path, record):
    path.write_text(json.dumps(record, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')

def main():
    assert Path(sys.executable).resolve() == PYTHON.resolve(), 'Use the selfcontrol environment.'
    OUT.mkdir(exist_ok=True)
    payload = (CASE / 'Proof.lean').read_bytes()
    assert not payload.startswith(b'\xef\xbb\xbf')
    assert not re.search(r'\b(sorry|sorryAx|axiom|native_decide)\b', payload.decode('utf-8'))
    assert payload.decode('utf-8').splitlines()[0] == 'import FormalConjectures.ErdosProblems.«307»'
    if '--inside' not in sys.argv:
        assert subprocess.check_output(['git', '-C', str(FC), 'rev-parse', 'HEAD'], text=True).strip() == PIN
        env = os.environ.copy()
        env.update(LEAN_SYSROOT=str(LEANROOT), LEAN_NUM_THREADS='1', PYTHONUTF8='1', ELAN_HOME='D:/elan')
        env['PATH'] = os.pathsep.join([str(LEANROOT / 'bin'), str(LEANROOT / 'lib/lean'), env.get('PATH', '')])
        env['LEAN_PATH'] = os.pathsep.join(map(str, [OUT / 'oleans', ROOT / '_manager2/util-overlay',
            FC / '.lake/build/lib/lean', *[p / '.lake/build/lib/lean' for p in PACKAGES.iterdir() if p.is_dir()]]))
        (OUT / 'lean-path.txt').write_text(env['LEAN_PATH'], encoding='utf-8')
        sys.path.insert(0, str(ROOT / '_manager'))
        from lean_runner import compile_task
        attempt = datetime.now().strftime('%Y%m%d-%H%M%S')
        log = OUT / f'runner-{attempt}.log'
        rc = compile_task([str(PYTHON), '-X', 'utf8', '-B', str(Path(__file__).resolve()),
            '--inside', sha(payload), attempt], CASE, log, env, 600, 5400,
            dedupe_key=str(CASE) + sha(payload) + sha(GUARD.encode('utf-8')))
        print(log.read_text(encoding='utf-8')[-14000:] if log.exists() else 'No compilation was started.', flush=True)
        return rc
    expected, attempt = sys.argv[-2:]
    assert sha(payload) == expected, 'Proof changed while waiting for the mutex.'
    lean = LEANROOT / 'bin/lean.exe'
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    print(version, flush=True)
    original = FC / 'FormalConjectures/ErdosProblems/307.lean'
    original_bytes = original.read_bytes()
    pinned = subprocess.check_output(['git', '-C', str(FC), 'show', PIN + ':FormalConjectures/ErdosProblems/307.lean'])
    assert original_bytes.replace(b'\r\n', b'\n') == pinned.replace(b'\r\n', b'\n')
    obj = OUT / 'oleans/FormalConjectures/ErdosProblems/307.olean'
    obj.parent.mkdir(parents=True, exist_ok=True)
    original_log = OUT / 'original-module.log'
    if not obj.exists():
        print('Compiling the original pinned module.', flush=True)
        with original_log.open('w', encoding='utf-8') as output:
            rc = subprocess.run([str(lean), '-j1', f'--root={FC}', '-o', str(obj), str(original)],
                stdout=output, stderr=subprocess.STDOUT).returncode
        if rc:
            text = original_log.read_text(encoding='utf-8')
            print(text, flush=True)
            record = dict(verdict='rejected', stage='original_import', exit_code=rc, proof_sha256=sha(payload),
                lean_version=version, fc_pin=PIN, source_log=original_log.name)
            save(OUT / 'local-exact-verdict.json', record)
            save(OUT / f'verdict-{attempt}.json', record)
            return rc
    audit = OUT / f'ExactAudit-{attempt}.lean'
    audit.write_bytes(payload + b'\n' + GUARD.encode('utf-8'))
    log = OUT / f'lean-{attempt}.log'
    print('Compiling the proof, exact subgoal guard, parent type guard, and axiom audits.', flush=True)
    with log.open('w', encoding='utf-8') as output:
        rc = subprocess.run([str(lean), '-j1', '-DmaxHeartbeats=800000', str(audit)],
            stdout=output, stderr=subprocess.STDOUT).returncode
    text = log.read_text(encoding='utf-8')
    print(text, flush=True)
    axioms = {}
    for name in AUDITED:
        match = re.search("'" + re.escape(name) + r"' depends on axioms: \[(.*?)\]", text, re.S)
        if match:
            axioms[name] = sorted(set(x.strip() for x in match[1].split(',') if x.strip()))
    passed = rc == 0 and len(axioms) == len(AUDITED)
    passed = passed and all(set(xs) <= {'propext', 'Classical.choice', 'Quot.sound'} for xs in axioms.values())
    passed = passed and payload == (CASE / 'Proof.lean').read_bytes()
    record = dict(verdict='accepted' if passed else 'rejected', stage='exact_subgoal_and_axioms', exit_code=rc,
        proof_sha256=sha(payload), proof_bytes=len(payload), exact_target=TARGET, registered_statement=(CASE / 'statement.txt').read_text(encoding='utf-8-sig').strip(),
        original_import='FormalConjectures.ErdosProblems.«307»', original_module_sha256=sha(original_bytes),
        parent_root='Erdos307.erdos_307.variants.coprime_one_notMem', parent_guard='exact type equality; no proof of parent claimed',
        root_guard=GUARD, axioms=axioms, lean_version=version, fc_pin=PIN, source_log=log.name,
        exact_audit=audit.name, exact_audit_sha256=sha(audit.read_bytes()),
        checked_at=datetime.now(timezone.utc).isoformat(), original_parent_proved_by_this_attempt=False,
        scope='independent exact two-denominators-per-side exclusion and quantitative bound')
    save(OUT / f'verdict-{attempt}.json', record)
    save(OUT / 'local-exact-verdict.json', record)
    print(json.dumps(record, ensure_ascii=False), flush=True)
    return 0 if passed else 1

if __name__ == '__main__':
    sys.exit(main())
