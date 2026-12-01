"""Verify the fixed original import, expanded targets and transitive axiom whitelist."""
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
REL = Path('FormalConjectures/GreensOpenProblems/65.lean')
NAMES = ['not_gap', 'separated', 'local_seven', 'interval_card_bound',
         'seven_block_bound', 'local_seven_sharp', 'integer_interval_bound']

def sha(b):
    return hashlib.sha256(b).hexdigest()

def save(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')

def main():
    assert Path(sys.executable).resolve() == PYTHON.resolve(), 'Use selfcontrol Python.'
    OUT.mkdir(exist_ok=True)
    proof = (CASE / 'Proof.lean').read_bytes()
    guard = (CASE / 'Guard.lean').read_bytes()
    assert proof.decode().splitlines()[0] == 'import FormalConjectures.GreensOpenProblems.«65»'
    assert not proof.startswith(b'\xef\xbb\xbf')
    assert not re.search(r'\b(sorry|sorryAx|axiom|native_decide)\b', proof.decode())
    digest = sha(proof + b'\0' + guard)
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
            '--inside', digest, attempt], CASE, log, env, 600, 5400, dedupe_key=str(CASE)+digest)
        if log.exists():
            print(log.read_text(encoding='utf-8')[-13000:])
        return rc
    expected, attempt = sys.argv[-2:]
    assert expected == digest, 'Frozen proof or guard changed while waiting.'
    lean = LEANROOT / 'bin/lean.exe'
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    print(version, flush=True)
    obj = (OUT / 'oleans' / REL).with_suffix('.olean')
    obj.parent.mkdir(parents=True, exist_ok=True)
    source = FC / REL
    if not obj.exists():
        log = OUT / 'original-module.log'
        with log.open('w', encoding='utf-8') as f:
            rc = subprocess.run([str(lean), '-j1', f'--root={FC}', '-o', str(obj), str(source)],
                                stdout=f, stderr=subprocess.STDOUT).returncode
        if rc:
            print(log.read_text(encoding='utf-8'), flush=True)
            save(OUT / 'local-exact-verdict.json', dict(verdict='original_import_failed', exit_code=rc,
                proof_sha256=sha(proof), source_log=log.name, lean_version=version))
            return rc
    audit = OUT / f'Audit-{attempt}.lean'
    audit.write_bytes(proof + b'\n' + guard)
    log = OUT / f'lean-{attempt}.log'
    with log.open('w', encoding='utf-8') as f:
        rc = subprocess.run([str(lean), '-j1', '-DmaxHeartbeats=800000', str(audit)],
                            stdout=f, stderr=subprocess.STDOUT).returncode
    output = log.read_text(encoding='utf-8')
    print(output, flush=True)
    audits = {}
    for suffix in NAMES:
        name = 'Green65.PrimeMinusOneFinite.' + suffix
        m = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[(.*?)\]", output, re.S)
        audits[name] = sorted(set(s.strip() for s in m[1].split(',') if s.strip())) if m else None
    ok = rc == 0 and all(a is not None and set(a) <= {'propext', 'Classical.choice', 'Quot.sound'}
                         for a in audits.values())
    ok = ok and proof == (CASE / 'Proof.lean').read_bytes() and guard == (CASE / 'Guard.lean').read_bytes()
    result = dict(verdict='accepted' if ok else 'rejected', exit_code=rc,
        proof_sha256=sha(proof), guard_sha256=sha(guard), axioms=audits, lean_version=version,
        fc_pin=PIN, original_import='FormalConjectures.GreensOpenProblems.«65»',
        original_module_sha256=sha(source.read_bytes()), parent_type_guard=True,
        expanded_root_guards=True, parent_conjecture_solved=False, source_log=log.name,
        checked_at=datetime.now(timezone.utc).isoformat())
    save(OUT / f'verdict-{attempt}.json', result)
    save(OUT / 'local-exact-verdict.json', result)
    print(json.dumps(result, ensure_ascii=False), flush=True)
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
