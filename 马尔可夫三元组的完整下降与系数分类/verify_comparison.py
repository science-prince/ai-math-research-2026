"""Recheck immutable comparison sources through the same public Lean mutex."""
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
OUT = ROOT / 'verification'
SRC = OUT / 'comparison-src'
LIB = OUT / 'comparison-lib'
PIN = Path('D:/elan/toolchains/leanprover--lean4---v4.33.1')
PACKAGES = Path('D:/LeanShared/lefttosolve-v4.33.1/packages')
RED = 'OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1'

def main():
    if Path(sys.executable).resolve() != PYTHON.resolve():
        raise RuntimeError(f'Use {PYTHON}')
    parser = argparse.ArgumentParser()
    parser.add_argument('--inside-lock', action='store_true')
    args = parser.parse_args()
    records = [
        ('upstream-reduction.lean', 'OMAReductions/R_wp_uniqueness_conjecture_for_markov_numbers_R1.lean',
         [RED+'.markov_coprime', RED+'.main']),
        ('pr-163861.lean', 'H1.lean', ['OMA.solution']),
        ('pr-163921.lean', 'H2.lean', ['OMA.MarkovTwicePrimePower.complete', 'OMA.solution']),
    ]
    hashes = {file: hashlib.sha256((ROOT/'source'/file).read_bytes()).hexdigest() for file,_,_ in records}
    if not args.inside_lock:
        sys.path.insert(0, str(SHARED))
        from lean_runner import compile_task
        key = json.dumps([str(ROOT), 'comparison', hashes], sort_keys=True)
        return compile_task([str(PYTHON), '-X', 'utf8', '-B', str(Path(__file__).resolve()), '--inside-lock'],
                            ROOT, OUT/'comparison-runner.log', os.environ | {'PYTHONUTF8':'1'}, 600, 5400, key)
    env = os.environ | {'LEAN_NUM_THREADS':'1', 'LEAN_SYSROOT':str(PIN),
        'LEAN_PATH':os.pathsep.join([str(LIB),str(ROOT/'.lake/build/lib/lean'),
          *[str(p/'.lake/build/lib/lean') for p in PACKAGES.iterdir() if p.is_dir()]]),
        'PATH':str(PIN/'bin')+os.pathsep+os.environ.get('PATH','')}
    results = []
    for file, dst, names in records:
        src = SRC / dst
        src.parent.mkdir(parents=True, exist_ok=True)
        original = (ROOT/'source'/file).read_bytes()
        if hashlib.sha256(original).hexdigest() != hashes[file]:
            raise RuntimeError('Source changed')
        src.write_bytes(original + ('\n' + '\n'.join('#print axioms '+n for n in names)+'\n').encode())
        target = LIB / Path(dst).with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        logpath = OUT / ('comparison-'+Path(file).stem+'.log')
        with logpath.open('wb') as stream:
            r = subprocess.run([str(PIN/'bin/lean.exe'),'-j1','-DmaxHeartbeats=2000000','-o',str(target),dst],
                               cwd=SRC,env=env,stdout=stream,stderr=subprocess.STDOUT)
        log = logpath.read_text(encoding='utf-8',errors='replace')
        audit = {}
        for name in names:
            m = re.search(r"'"+re.escape(name)+r"' depends on axioms: \[(.*?)\]",log,re.S)
            audit[name] = sorted(t.strip() for t in m[1].split(',') if t.strip()) if m else None
        ok = r.returncode == 0 and all(v is not None and set(v) <= {'propext','Classical.choice','Quot.sound'} for v in audit.values())
        results.append({'file':file,'source_sha256':hashes[file],'exit_code':r.returncode,'verdict':'accepted' if ok else 'rejected',
                        'axioms':audit,'log':logpath.name})
        print(json.dumps(results[-1]),flush=True)
        if not ok:
            print(log[-6000:],flush=True)
    receipt = {'checked_at':datetime.now(timezone.utc).isoformat(),'scope':'comparison sources only; no original conjecture proof',
               'results':results,'all_accepted':all(x['verdict']=='accepted' for x in results)}
    (OUT/'comparison-verdict.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
    return 0 if receipt['all_accepted'] else 1

if __name__ == '__main__':
    raise SystemExit(main())
