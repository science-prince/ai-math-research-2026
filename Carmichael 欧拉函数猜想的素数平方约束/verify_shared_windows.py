"""Verify this one independent subtheorem using the shared locked runner."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
CASE = ROOT
OUT = CASE / 'verification'
SHARED = Path('E:/我的文件（Vibe Coding）/AI4MATH/小题狂练/_manager')
FC = SHARED / 'fc'
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
PY = Path('D:/Anaconda3/envs/selfcontrol/python.exe')
LEAN = Path('D:/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe')
MODULE = 'FormalConjectures.Wikipedia.CarmichaelTotient'

def run_logged(args, logfile, env):
    with logfile.open('w', encoding='utf-8') as out:
        return subprocess.run(args, cwd=CASE, env=env, stdout=out, stderr=subprocess.STDOUT).returncode

def main():
    if Path(sys.executable).resolve() != PY.resolve():
        raise RuntimeError('Use the selfcontrol environment')
    env = os.environ.copy()
    overlay = OUT / 'fc-oleans'
    search = [overlay, SHARED.parent / '_manager2/util-overlay', FC / '.lake/build/lib/lean']
    search += sorted(Path('D:/LeanShared/lefttosolve-v4.33.1/packages').glob('*/.lake/build/lib/lean'))
    env['LEAN_PATH'] = os.pathsep.join(map(str, search))
    env['LEAN_NUM_THREADS'] = '1'
    env['PYTHONUTF8'] = '1'
    env['LEAN_SYSROOT'] = str(LEAN.parent.parent)
    env['PATH'] = str(LEAN.parent) + os.pathsep + str(LEAN.parent.parent / 'lib/lean') + os.pathsep + env['PATH']
    proof = CASE / 'Proof.lean'
    payload = proof.read_bytes()
    digest = hashlib.sha256(payload).hexdigest()
    if '--inside' not in sys.argv:
        if re.search(r'\b(sorry|sorryAx|axiom|native_decide)\b', payload.decode('utf-8')):
            raise ValueError('Forbidden token in proof')
        actual = subprocess.check_output(['git','-C',str(FC),'rev-parse','HEAD'],text=True).strip()
        if actual != PIN:
            raise ValueError('Wrong pin')
        guard = '''
example : ∀ {n p : ℕ}, 0 < n →
    ¬ _root_.CarmichaelTotient.CarmichaelTotientFor n → Nat.Prime p →
    (p - 1) ^ 2 ∣ n → p ^ 2 ∣ n :=
  @_root_.CarmichaelTotient.Counterexample.prime_square_forcing
example : ∀ {n : ℕ}, 0 < n →
    ¬ _root_.CarmichaelTotient.CarmichaelTotientFor n → 3261636 ∣ n :=
  @_root_.CarmichaelTotient.Counterexample.forced_divisor
#print axioms CarmichaelTotient.Counterexample.prime_square_forcing
#print axioms CarmichaelTotient.Counterexample.forced_divisor
'''
        (OUT / 'OriginalImport.lean').write_bytes(payload + guard.encode())
        attempt = datetime.now().strftime('%Y%m%d-%H%M%S')
        # Use runner.compile_task so the public mutex guards the entire import/proof check.
        sys.dont_write_bytecode = True
        sys.path.insert(0,str(SHARED))
        import lean_runner
        rc = lean_runner.compile_task([str(PY),'-X','utf8','-B',str(Path(__file__)), '--inside'],
            CASE,OUT/f'runner-{attempt}.log',env,300,5400,str(proof)+digest)
        if (OUT/'original-import.log').exists():
            log=(OUT/'original-import.log').read_text(encoding='utf-8')
            (OUT/f'original-import-{attempt}.log').write_text(log,encoding='utf-8')
            print(log[-16000:])
        return rc
    obj = overlay / 'FormalConjectures/Wikipedia/CarmichaelTotient.olean'
    if not obj.exists():
        obj.parent.mkdir(parents=True, exist_ok=True)
        rc = run_logged([str(LEAN),f'--root={FC}','-Dwarn.sorry=false','-o',str(obj),
            str(FC/'FormalConjectures/Wikipedia/CarmichaelTotient.lean')],OUT/'import.log',env)
        if rc:
            print((OUT/'import.log').read_text(encoding='utf-8'))
            return rc
    rc=run_logged([str(LEAN),'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
        str(OUT/'OriginalImport.lean')],OUT/'original-import.log',env)
    log=(OUT/'original-import.log').read_text(encoding='utf-8')
    names=['CarmichaelTotient.Counterexample.prime_square_forcing','CarmichaelTotient.Counterexample.forced_divisor']
    axioms={}
    for name in names:
        match=re.search("'"+re.escape(name)+"' depends on axioms: \\[(.*?)\\]",log,re.S)
        axioms[name]=[a.strip() for a in match[1].split(',') if a.strip()] if match else None
    accepted=rc==0 and proof.read_bytes()==payload and all(
        a is not None and set(a)<= {'propext','Classical.choice','Quot.sound'} for a in axioms.values())
    record={'scope':'independent subtheorem, original import and explicit root guards; not the parent conjecture',
        'verdict':'accepted' if accepted else 'rejected','exit_code':rc,'proof_sha256':digest,
        'fc_pin':PIN,'lean_toolchain':'leanprover/lean4:v4.33.1','module':MODULE,
        'axioms':axioms,'checked_at':datetime.now(timezone.utc).isoformat()}
    (OUT/'local-exact-verdict.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(record,indent=2))
    baseline=CASE/'source/Baseline.lean'
    if accepted and baseline.exists():
        baseline_bytes=baseline.read_bytes()
        brc=run_logged([str(LEAN),'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',str(baseline)],
            OUT/'baseline.log',env)
        blog=(OUT/'baseline.log').read_text(encoding='utf-8')
        match=re.search("'CarmichaelBaseline.prime_square_forcing' depends on axioms: \\[(.*?)\\]",blog,re.S)
        bax=[a.strip() for a in match[1].split(',') if a.strip()] if match else None
        brecord={'verdict':'accepted' if brc==0 and bax is not None and set(bax)<={'propext','Classical.choice','Quot.sound'} else 'rejected',
            'exit_code':brc,'sha256':hashlib.sha256(baseline_bytes).hexdigest(),'axioms':bax,
            'scope':'verbatim existing helper closure with same-target wrapper; not our contribution',
            'checked_at':datetime.now(timezone.utc).isoformat()}
        (OUT/'baseline-verdict.json').write_text(json.dumps(brecord,indent=2)+'\n',encoding='utf-8')
        print(json.dumps(brecord,indent=2))
    return 0 if accepted else 1

if __name__=='__main__':
    sys.exit(main())
