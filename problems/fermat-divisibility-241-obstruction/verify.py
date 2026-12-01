"""Compile the actual proof and explicit root guard; audit every designated result."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE=Path(__file__).resolve().parent
EXPECTED='02ab452c9f7f32115760f2ed082ea130870e6f9e0552eda62c939947819fecb7'
NAMES={f'OMA.A000215_Residual241.{n}' for n in (
    'necessary_congruences','excluded_classes','original_residue_count',
    'remaining_residue_count','residue_period')}
ALLOWED={'propext','Classical.choice','Quot.sound'}

def sha(b): return hashlib.sha256(b).hexdigest()

def inspect(log,exit_code):
    axioms={name:sorted(set(a.strip() for a in names.split(',') if a.strip()))
        for name,names in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",log,re.S)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms",log): axioms[name]=[]
    assert exit_code==0 and 'error:' not in log, 'Lean did not accept this file'
    assert set(axioms)==NAMES, 'Missing or unexpected axiom reports'
    assert all(set(v)<=ALLOWED for v in axioms.values()), 'Disallowed axiom'
    return axioms

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-existing',action='store_true')
    parser.add_argument('--runner',type=Path)
    parser.add_argument('--packages',type=Path)
    parser.add_argument('--lake',action='store_true')
    args=parser.parse_args()
    if os.name=='nt':
        assert Path(sys.executable).resolve()==Path('D:/Anaconda3/envs/selfcontrol/python.exe').resolve()
    proof=(HERE/'Main.lean').read_bytes()
    suffix=(HERE/'verification/AuditSuffix.lean.txt').read_bytes()
    assert sha(proof)==EXPECTED, 'The proof differs from the released candidate'
    assert not re.search(rb'\b(sorry|sorryAx|axiom|native_decide|admit)\b',proof)
    if args.check_existing:
        verdict=json.loads((HERE/'verification/local-verdict.json').read_text(encoding='utf-8'))
        assert verdict['proof_sha256']==sha(proof)
        assert verdict['root_guard'].encode('utf-8')==suffix
        assert (HERE/'verification/Checked.lean.txt').read_bytes()==proof+suffix
        log=(HERE/'verification/local-lean.log').read_text(encoding='utf-8')
        axioms=inspect(log,verdict['exit_code'])
        assert axioms==verdict['axioms']
        print('Existing frozen proof, exact audit input, logs and axiom receipt match. No compilation performed.')
        return
    out=HERE/'verification/current';out.mkdir(exist_ok=True)
    audit=out/'Audit.lean';audit.write_bytes(proof+suffix)
    logpath=out/'lean.log'
    env=os.environ.copy();env['LEAN_NUM_THREADS']='1'
    if args.runner:
        assert args.packages and args.runner.is_file()
        assert (args.packages/'mathlib/Mathlib.lean').is_file()
        pin=subprocess.check_output(['git','-C',str(args.packages/'mathlib'),'rev-parse','HEAD'],text=True).strip()
        assert pin=='0df444a360eaa60ab8c11dca51a86af692955474'
        env['LEAN_PATH']=os.pathsep.join(str(p/'.lake/build/lib/lean') for p in args.packages.iterdir() if p.is_dir())
        cmd=[sys.executable,'-X','utf8','-B',str(args.runner),'--cwd',str(HERE),'--log',str(logpath),
             '--timeout','350','--wait-timeout','5400','--dedupe-key','fermat-241:'+sha(proof+suffix),
             '--lean','--','-DautoImplicit=false','-DmaxRecDepth=4096','-DmaxHeartbeats=800000',str(audit)]
        cp=subprocess.run(cmd,env=env)
    else:
        if os.name=='nt': raise RuntimeError('This shared Windows host requires --runner and --packages')
        if not args.lake: raise RuntimeError('Choose --lake or the shared-runner path')
        version=subprocess.check_output(['lake','env','lean','--version'],cwd=HERE,env=env,text=True)
        assert 'version 4.33.1' in version
        with logpath.open('w',encoding='utf-8') as log:
            cp=subprocess.run(['lake','env','lean','-DautoImplicit=false','-DmaxRecDepth=4096',
                '-DmaxHeartbeats=800000',str(audit)],cwd=HERE,env=env,stdout=log,stderr=subprocess.STDOUT)
    log=logpath.read_text(encoding='utf-8',errors='replace')
    print(log,end='')
    axioms=inspect(log,cp.returncode)
    receipt={'checked_at':datetime.now(timezone.utc).isoformat(),'exit_code':cp.returncode,
        'proof_sha256':sha(proof),'audit_sha256':sha(proof+suffix),'axioms':axioms,'verdict':'accepted'}
    (out/'verdict.json').write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf-8')
    print('Exact standalone theorem and all designated axiom checks passed.')

if __name__=='__main__': main()
