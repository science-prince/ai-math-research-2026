"""Pinned, serialized Windows verification using the shared read-only Lean cache."""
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
ROOT = Path(__file__).resolve().parent
PYTHON = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
SHARED = ROOT.parents[1] / '_manager'
PACKAGES = Path('D:/LeanShared/lefttosolve-v4.33.1/packages')
TOOLCHAIN = Path('D:/elan/toolchains/leanprover--lean4---v4.33.1')
OUT = ROOT / 'verification'
LIB = ROOT / '.lake/build/lib/lean'
TARGETS = ['MarkovHurwitz.' + n for n in [
    'Solution.vieta', 'ordered_descent', 'generation_iff', 'coefficient_classification',
    'original_target_type_guard', 'expanded_generation', 'normalized_generation']]
FILES = ['Proof.lean', 'ExactAudit.lean', 'OMAStatements/S_wp_uniqueness_conjecture_for_markov_numbers.lean',
         'lean-toolchain', 'lakefile.toml', 'lake-manifest.json']

def hashes():
    return {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in FILES}

def main():
    if Path(sys.executable).resolve() != PYTHON.resolve():
        raise RuntimeError(f'Use {PYTHON}')
    p = argparse.ArgumentParser()
    p.add_argument('--inside-lock', action='store_true')
    args = p.parse_args()
    OUT.mkdir(exist_ok=True)
    inputs = hashes()
    if not args.inside_lock:
        manifest = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8-sig'))
        pins = {}
        for package in manifest['packages']:
            actual = subprocess.check_output(['git', '-C', str(PACKAGES / package['name']),
                                               'rev-parse', 'HEAD'], text=True).strip()
            if actual != package['rev']:
                raise RuntimeError('Shared dependency pin mismatch: ' + package['name'])
            pins[package['name']] = actual
        (OUT / 'shared-package-pins.json').write_text(json.dumps(pins, indent=2) + '\n', encoding='utf-8')
        for file in ['Proof.lean', 'ExactAudit.lean']:
            text = (ROOT / file).read_text(encoding='utf-8')
            if re.search(r'\b(sorry|sorryAx|axiom|native_decide|admit)\b', text):
                raise RuntimeError(f'Forbidden proof token in {file}')
        sys.path.insert(0, str(SHARED))
        from lean_runner import compile_task
        key = json.dumps([str(ROOT), inputs], sort_keys=True)
        env = os.environ | {'PYTHONUTF8': '1', 'LEAN_NUM_THREADS': '1'}
        return compile_task([str(PYTHON), '-X', 'utf8', '-B', str(Path(__file__).resolve()),
                             '--inside-lock'], ROOT, OUT / 'final-runner.log', env,
                            600, 5400, key)
    LIB.mkdir(parents=True, exist_ok=True)
    env = os.environ | {
        'LEAN_PATH': os.pathsep.join([str(LIB), *[str(p / '.lake/build/lib/lean')
                                                   for p in PACKAGES.iterdir() if p.is_dir()]]),
        'LEAN_SYSROOT': str(TOOLCHAIN), 'LEAN_NUM_THREADS': '1',
        'PATH': str(TOOLCHAIN / 'bin') + os.pathsep + os.environ.get('PATH', '')}
    logs = []
    for name, src in [('source-import', FILES[2]), ('proof', 'Proof.lean'), ('exact-audit', 'ExactAudit.lean')]:
        target = LIB / Path(src).with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        command = [str(TOOLCHAIN / 'bin/lean.exe'), '-j1', '-DautoImplicit=false',
                   '-DmaxHeartbeats=1000000', '-o', str(target), src]
        with (OUT / (name + '.log')).open('wb') as stream:
            result = subprocess.run(command, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
        logs.append({'source': src, 'exit_code': result.returncode, 'log': name + '.log'})
        if result.returncode:
            print((OUT / (name + '.log')).read_text(encoding='utf-8', errors='replace'))
            return result.returncode
    log = (OUT / 'exact-audit.log').read_text(encoding='utf-8')
    audit = {}
    for name in TARGETS:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[(.*?)\]", log, re.S)
        if match:
            axioms = sorted(x.strip() for x in match[1].split(',') if x.strip())
        elif f"'{name}' does not depend on any axioms" in log:
            axioms = []
        else:
            raise RuntimeError('Missing axiom output for ' + name)
        if not set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}:
            raise RuntimeError('Disallowed axioms: ' + repr(axioms))
        audit[name] = axioms
    if inputs != hashes():
        raise RuntimeError('Input changed during verification')
    receipt = {'verdict': 'accepted', 'scope': 'independent exact target and original predicate bridge; not parent conjecture',
               'checked_at': datetime.now(timezone.utc).isoformat(), 'toolchain': 'leanprover/lean4:v4.33.1',
               'mathlib_rev': '0df444a360eaa60ab8c11dca51a86af692955474',
               'proof_sha256': inputs['Proof.lean'], 'input_sha256': inputs, 'axioms': audit,
               'compilations': logs, 'original_parent_proved': False, 'exit_code': 0}
    (OUT / 'local-exact-verdict.json').write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(receipt, ensure_ascii=False, indent=2))
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
