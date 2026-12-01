from pathlib import Path
import os, subprocess, sys, hashlib
R = Path(__file__).resolve().parent
BASE = Path(os.environ.get('AI4MATH_SHARED_ROOT', str(R.parent.parent)))
FC = BASE / '_manager/fc'
PACK = Path('D:/LeanShared/lefttosolve-v4.33.1/packages')
paths = [R/'.lake/build/lib/lean', R/'verification/fc-oleans', BASE/'_manager2/util-overlay', FC/'.lake/build/lib/lean']
paths += [p/'.lake/build/lib/lean' for p in PACK.iterdir() if p.is_dir()]
os.environ['LEAN_PATH'] = ';'.join(map(str, paths))
if sys.argv[1] == 'import':
    src = FC/'FormalConjectures/Wikipedia/PerfectNumbers.lean'
    dst = R/'verification/fc-oleans/FormalConjectures/Wikipedia/PerfectNumbers.olean'
    dst.parent.mkdir(parents=True, exist_ok=True)
    args = ['-j1', f'--root={FC}', '-o', str(dst), str(src)]
    tag = 'original-import'
else:
    src = R/sys.argv[1]
    tag = sys.argv[2] if len(sys.argv)>2 else 'proof'
    args = ['-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
    if len(sys.argv)>3 and sys.argv[3]=='--emit':
        dst=R/'.lake/build/lib/lean'/src.with_suffix('.olean').name
        dst.parent.mkdir(parents=True,exist_ok=True)
        args += ['-o',str(dst)]
    args += [str(src)]
key = hashlib.sha256(src.read_bytes()).hexdigest()
cmd = [sys.executable, str(BASE/'_manager/lean_runner.py'), '--cwd', str(R), '--log', str(R/'verification'/f'{tag}.log'), '--timeout', '400', '--wait-timeout', '5400', '--dedupe-key', str(R)+key, '--lean', '--', *args]
sys.exit(subprocess.call(cmd))
