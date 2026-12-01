"""Compile only in the shared public mutex, with all outputs local to this worker."""
import hashlib, json, os, pathlib, subprocess, sys
from datetime import datetime
ROOT = pathlib.Path(__file__).resolve().parent
BASE = ROOT.parent
FC = BASE / '_manager/fc'
PYTHON = pathlib.Path('D:/Anaconda3/envs/selfcontrol/python.exe')
RUNNER = BASE / '_manager/lean_runner.py'
assert pathlib.Path(sys.executable).resolve() == PYTHON.resolve()
out = ROOT / 'verification'
overlay = out / 'oleans'
overlay.mkdir(exist_ok=True)
paths = [overlay, BASE / '_manager2/util-overlay', FC / '.lake/build/lib/lean']
paths += [p / '.lake/build/lib/lean' for p in pathlib.Path('D:/LeanShared/lefttosolve-v4.33.1/packages').iterdir() if p.is_dir()]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), ELAN_HOME='D:/elan')
def run(label, args, sha):
    stamp = datetime.now().strftime('%Y%m%d-%H%M%S')
    log = out / f'{stamp}-{label}.log'
    cmd = [str(PYTHON), '-X', 'utf8', str(RUNNER), '--cwd', str(ROOT), '--log', str(log),
           '--timeout', '600', '--wait-timeout', '3600', '--dedupe-key', str(ROOT)+label+sha,
           '--lean', '--', '-j1', *args]
    rc = subprocess.call(cmd, env=env)
    print(log.read_text(encoding='utf-8', errors='replace'))
    return rc, log
src = FC / 'FormalConjectures/ErdosProblems/888.lean'
olean = overlay / 'FormalConjectures/ErdosProblems/888.olean'
if not olean.exists():
    olean.parent.mkdir(parents=True, exist_ok=True)
    rc, _ = run('import888', [f'--root={FC}', '-Dwarn.sorry=false', '-o', str(olean), str(src)], hashlib.sha256(src.read_bytes()).hexdigest())
    if rc: sys.exit(rc)
proof = ROOT / 'Proof.lean'
sha = hashlib.sha256(proof.read_bytes()).hexdigest()
rc, log = run('proof', [str(proof)], sha)
(out/'latest-check.json').write_text(json.dumps({'exit_code':rc,'proof_sha256':sha,'log':str(log)},indent=2),encoding='utf-8')
sys.exit(rc)
