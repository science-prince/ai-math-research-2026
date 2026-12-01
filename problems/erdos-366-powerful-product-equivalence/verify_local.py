"""Exact local check; all Lean calls use the authorized shared Windows mutex runner."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

case = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--shared-root', type=Path, default=case.parent.parent,
                    help='AI4MATH 小题狂练 directory containing the approved _manager caches')
batch = parser.parse_args().shared_root.resolve()
fc = batch / '_manager/fc'
runner = batch / '_manager/lean_runner.py'
assert Path(sys.executable).resolve() == Path('D:/Anaconda3/envs/selfcontrol/python.exe').resolve()
assert subprocess.check_output(['git','-C',str(fc),'rev-parse','HEAD']).decode().strip() == '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
subprocess.run(['git','-C',str(fc),'diff','--exit-code','HEAD','--',
                'FormalConjectures/ErdosProblems/366.lean','FormalConjecturesForMathlib/Data/Nat/Full.lean',
                'lean-toolchain','lake-manifest.json'], check=True)
out = case / 'verification'
build = case / '.build'
build.mkdir(exist_ok=True)
proof = case / 'Proof.lean'
payload = proof.read_bytes()
sha = hashlib.sha256(payload).hexdigest()
assert not re.search(r'\b(sorry|sorryAx|axiom|native_decide)\b', payload.decode())
pins = json.loads((case / 'source/pins.json').read_text(encoding='utf-8'))
for line in (case / 'source-hashes.sha256').read_text(encoding='utf-8').splitlines():
    expected, relative = line.split('  ', 1)
    assert hashlib.sha256((case / relative).read_bytes()).hexdigest() == expected, relative
for dep in pins['dependencies']:
    src = case / (dep['module'].replace('.', '/') + '.lean')
    assert hashlib.sha256(src.read_bytes()).hexdigest() == dep['sha256'], 'Modified original import'
paths = [build, batch / '_manager2/util-overlay', fc / '.lake/build/lib/lean']
paths += [p / '.lake/build/lib/lean' for p in Path('D:/LeanShared/lefttosolve-v4.33.1/packages').iterdir() if p.is_dir()]
env = os.environ | {'LEAN_PATH': os.pathsep.join(map(str, paths)), 'PYTHONUTF8': '1'}
def run(label, args, cwd=case):
    key = f'admin4-005:{label}:{sha}'
    cp = subprocess.run([sys.executable,'-B','-X','utf8',str(runner), '--lean',
                         '--cwd',str(cwd),'--log',str(out / (label + '.log')),
                         '--timeout','500','--wait-timeout','5400','--dedupe-key',key,
                         '--','-j','1','-M','12000',*args], env=env)
    if cp.returncode:
        print((out / (label + '.log')).read_text(encoding='utf-8',errors='replace')[-7000:])
        sys.exit(cp.returncode)
for module, src, source_root in [
    ('FormalConjectures.ErdosProblems.366', fc / 'FormalConjectures/ErdosProblems/366.lean', fc),
    ('OMAReductions.R_Erdos366_erdos_366_R1',case / 'OMAReductions/R_Erdos366_erdos_366_R1.lean',case),
    ('OMAReductions.R_Erdos366_erdos_366_R1_H1_R1',case / 'OMAReductions/R_Erdos366_erdos_366_R1_H1_R1.lean',case),
]:
    obj = build / (module.replace('.', '/') + '.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    stamp = obj.with_suffix('.source.sha256')
    source_hash = hashlib.sha256(src.read_bytes()).hexdigest()
    if not obj.exists() or not stamp.exists() or stamp.read_text().strip() != source_hash:
        run('import-' + module.split('.')[-1], ['--root='+str(source_root),'-o',str(obj),str(src)])
        stamp.write_text(source_hash+'\n',encoding='utf-8')
run('exact', ['Proof.lean'])
assert proof.read_bytes() == payload, 'Proof changed during verification'
log = (out / 'exact.log').read_text(encoding='utf-8')
audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
assert len(audits) == 5
allowed = {'propext','Classical.choice','Quot.sound'}
axioms = {name:sorted(x.strip() for x in vals.split(',') if x.strip()) for name,vals in audits}
assert all(set(v) <= allowed for v in axioms.values())
assert 'sorryAx' not in log and ': error' not in log
verdict = {
    'verdict':'accepted', 'scope':'local exact original-import/root guard and five declarations',
    'problem_id':'Erdos366.erdos_366.R1.H1.R1.H2','proof_sha256':sha,
    'exit_code':0,'axioms':axioms,'checked_at':datetime.now(timezone.utc).isoformat(),
    'official_status':'not_required_per_user',
    'root_guard':'example : _root_.OMA.R_Erdos366_erdos_366_R1_H1_R1.H2 := _root_.OMA.solution',
    'lean':'leanprover/lean4:v4.33.1',
    'pins':pins,
}
(out / 'local-exact-verdict.json').write_text(json.dumps(verdict,ensure_ascii=False,indent=2),encoding='utf-8')
print(json.dumps(verdict,ensure_ascii=False,indent=2))
