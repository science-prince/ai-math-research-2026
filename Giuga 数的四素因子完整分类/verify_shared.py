"""Reproduce the exact audit using read-only pinned caches and the shared mutex."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PIN='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
MATHLIB='0df444a360eaa60ab8c11dca51a86af692955474'
PYTHON=Path('D:/Anaconda3/envs/selfcontrol/python.exe')
ALLOWED={'propext','Classical.choice','Quot.sound'}
NAMES=['reciprocal_integer','reciprocal_eq_one','first_two','classification','product_classification','excludes_korselt']
R=Path(__file__).resolve().parent

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def git_head(path):
    return subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()

def verify_manifest(fc):
    manifest=json.loads((R/'lake-manifest.json').read_text(encoding='utf-8-sig'))
    original=json.loads((fc/'lake-manifest.json').read_text(encoding='utf-8-sig'))
    selected={p['name']:p for p in manifest['packages']}
    assert selected['formal_conjectures']['rev']==PIN
    for p in original['packages']:
        assert selected[p['name']]['rev']==p['rev'], p['name']
        assert selected[p['name']]['url']==p['url'], p['name']

def main():
    if Path(sys.executable).resolve()!=PYTHON.resolve():
        raise RuntimeError(f'Use {PYTHON}')
    sys.stdout.reconfigure(encoding='utf-8')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--fc',type=Path,required=True)
    ap.add_argument('--packages',type=Path,required=True)
    ap.add_argument('--util-overlay',type=Path,required=True)
    ap.add_argument('--runner',type=Path,required=True)
    ap.add_argument('--reuse-verified',action='store_true')
    args=ap.parse_args()
    assert git_head(args.fc)==PIN
    assert git_head(args.packages/'mathlib')==MATHLIB
    verify_manifest(args.fc)
    proof=R/'Proof.lean'
    audit=R/'ExactAudit.lean'
    body=proof.read_bytes()
    assert body.startswith(b'/-') and b'import FormalConjectures.Wikipedia.AgohGiuga\n' in body
    # These source files intentionally contain none of the forbidden proof constructs.
    for src in [proof,audit]:
        assert not re.search(r'\b(sorry|sorryAx|axiom|native_decide)\b',src.read_text(encoding='utf-8'))
    out=R/'verification'
    out.mkdir(exist_ok=True)
    receipt=out/'local-exact-verdict.json'
    if args.reuse_verified and receipt.exists():
        d=json.loads(receipt.read_text())
        if d['verdict']=='accepted' and d['proof_sha256']==sha(proof) and d['audit_sha256']==sha(audit):
            for axioms in d['axioms'].values():
                assert set(axioms)<=ALLOWED
            assert d['fc_pin']==PIN and d['mathlib_pin']==MATHLIB
            print('Reused same-source accepted receipt; no Lean process started.')
            return 0
    overlay=out/'fc-oleans'
    original_src=args.fc/'FormalConjectures/Wikipedia/AgohGiuga.lean'
    assert sha(original_src)==sha(R/'source/OriginalAgohGiuga.lean')
    original_obj=overlay/'FormalConjectures/Wikipedia/AgohGiuga.olean'
    original_obj.parent.mkdir(parents=True,exist_ok=True)
    paths=[overlay,args.util_overlay,args.fc/'.lake/build/lib/lean']
    paths.extend(p/'.lake/build/lib/lean' for p in args.packages.iterdir() if p.is_dir())
    env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,paths)),'PYTHONUTF8':'1','LEAN_NUM_THREADS':'1'}
    stamp=datetime.now(timezone.utc).strftime('%Y%m%d-%H%M%S')
    def run(tag,source,extra):
        log=out/f'{tag}-{stamp}.log'
        key=str(R)+sha(source)+tag
        cmd=[str(PYTHON),str(args.runner),'--cwd',str(R),'--log',str(log),'--timeout','300',
             '--wait-timeout','5400','--dedupe-key',key,'--lean','--',*extra,str(source)]
        rc=subprocess.call(cmd,env=env)
        return rc,log
    # Rebuild this one original module locally if the private object is absent.
    if not original_obj.exists():
        rc,_=run('original-import',original_src,[f'--root={args.fc}','-o',str(original_obj)])
        if rc:
            return rc
    a=audit.read_text(encoding='utf-8')
    assert a.startswith('import Proof\n')
    combined=out/'ExactCombined.lean'
    combined.write_bytes(body+b'\n'+a.removeprefix('import Proof\n').encode())
    proof_hash=sha(proof)
    audit_hash=sha(audit)
    rc,log=run('exact',combined,['-DautoImplicit=false','-DrelaxedAutoImplicit=false'])
    text=log.read_text(encoding='utf-8')
    axioms={}
    for name in NAMES:
        full='AgohGiuga.FourPrimeFactors.'+name
        hits=re.findall("'"+re.escape(full)+r"' depends on axioms: \[(.*?)\]",text,re.S)
        assert hits,full
        sets=[{x.strip() for x in hit.split(',') if x.strip()} for hit in hits]
        assert all(s==sets[0] for s in sets)
        axioms[full]=sorted(sets[0])
    success=(rc==0 and all(set(x)<=ALLOWED for x in axioms.values()) and
             sha(proof)==proof_hash and sha(audit)==audit_hash and ': error:' not in text)
    result={'verdict':'accepted' if success else 'rejected','exit_code':rc,
        'scope':'exact original import, expanded independent root guards; parent type only',
        'fc_pin':PIN,'mathlib_pin':MATHLIB,'lean_toolchain':'leanprover/lean4:v4.33.1',
        'proof_sha256':proof_hash,'audit_sha256':audit_hash,'combined_sha256':sha(combined),
        'axioms':axioms,'log':log.name,'checked_at':datetime.now(timezone.utc).isoformat()}
    (out/f'reproduction-{stamp}.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
    return 0 if success else 1

if __name__=='__main__':
    sys.exit(main())
