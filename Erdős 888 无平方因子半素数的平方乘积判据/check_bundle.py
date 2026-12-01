"""Exact source/import/root/axiom audit through the shared lean_runner mutex."""
import hashlib, json, os, pathlib, re, subprocess, sys
from datetime import datetime, timezone
ROOT = pathlib.Path(__file__).resolve().parent
BASE = ROOT.parent
FC = BASE / '_manager/fc'
PYTHON = pathlib.Path('D:/Anaconda3/envs/selfcontrol/python.exe')
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
assert pathlib.Path(sys.executable).resolve() == PYTHON.resolve()
out = ROOT / 'verification'
overlay = out / 'oleans'
sources = ['Proof.lean', 'Audit.lean', 'ExactH2.lean', 'source/OriginalReduction.lean',
           'source/main-Erdos888.erdos_888.variants.semiprimes.R1.H2.lean']
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
hashes = {p: sha(ROOT/p) for p in sources}
if '--inside' not in sys.argv:
    assert subprocess.check_output(['git','-C',str(FC),'rev-parse','HEAD'],text=True).strip() == PIN
    stamp = datetime.now().strftime('%Y%m%d-%H%M%S')
    run_dir = out / ('bundle-' + stamp)
    run_dir.mkdir()
    (run_dir/'input-hashes.json').write_text(json.dumps(hashes,indent=2),encoding='utf-8')
    env = dict(os.environ, ELAN_HOME='D:/elan')
    args = [str(PYTHON),'-X','utf8',str(BASE/'_manager/lean_runner.py'),
        '--cwd',str(ROOT),'--log',str(run_dir/'runner.log'),'--timeout','700',
        '--wait-timeout','3600','--dedupe-key',str(ROOT)+json.dumps(hashes,sort_keys=True),
        '--','+leanprover/lean4:v4.33.1','-d',str(FC),'env',str(PYTHON),'-X','utf8','-B',
        str(pathlib.Path(__file__).resolve()),'--inside',str(run_dir)]
    rc = subprocess.call(args,env=env)
    print((run_dir/'runner.log').read_text(encoding='utf-8',errors='replace'))
    sys.exit(rc)
run_dir = pathlib.Path(sys.argv[-1])
assert hashes == json.loads((run_dir/'input-hashes.json').read_text())
paths = [overlay, BASE/'_manager2/util-overlay', FC/'.lake/build/lib/lean']
paths += [p/'.lake/build/lib/lean' for p in pathlib.Path('D:/LeanShared/lefttosolve-v4.33.1/packages').iterdir() if p.is_dir()]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)))
lean = 'D:/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean.exe'
def leanrun(label, src, obj=None, root=ROOT, extra=()):
    args = [lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',f'--root={root}',*extra]
    if obj:
        obj.parent.mkdir(parents=True,exist_ok=True)
        args += ['-o',str(obj)]
    args += [str(src)]
    log = run_dir/(label+'.log')
    with log.open('w',encoding='utf-8') as f:
        cp = subprocess.run(args,cwd=ROOT,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=250)
    print(label,cp.returncode,flush=True)
    if cp.returncode:
        print(log.read_text(encoding='utf-8'),flush=True)
        sys.exit(cp.returncode)
    return log.read_text(encoding='utf-8')
red = ROOT/'OMAReductions/R_Erdos888_erdos_888_variants_semiprimes_R1.lean'
red.parent.mkdir(exist_ok=True)
red.write_bytes((ROOT/'source/OriginalReduction.lean').read_bytes())
leanrun('original-reduction',red,overlay/'OMAReductions/R_Erdos888_erdos_888_variants_semiprimes_R1.olean')
leanrun('proof',ROOT/'Proof.lean',overlay/'Proof.olean')
text = leanrun('expanded-root-audit',ROOT/'Audit.lean')
text += leanrun('exact-original-H2',ROOT/'ExactH2.lean')
baseline = run_dir/'Baseline.lean'
baseline.write_bytes((ROOT/sources[-1]).read_bytes()+b'\nexample : _root_.OMA.R_Erdos888_erdos_888_variants_semiprimes_R1.H2 := _root_.OMA.solution\n#print axioms OMA.solution\n')
base_text = leanrun('baseline-exact-H2',baseline)
targets = ['Erdos888.SquarefreeSemiprimes.square_product_iff_pairing',
           'Erdos888.SquarefreeSemiprimes.ordered_product',
           'Erdos888.SquarefreeSemiprimes.requiredCondition','OMA.solution']
axioms = {}
for target in targets:
    match = re.search("'"+re.escape(target)+r"' depends on axioms: \[(.*?)\]",text,re.S)
    assert match, (target,text)
    axioms[target] = sorted({s.strip() for s in match[1].split(',') if s.strip()})
    assert set(axioms[target]) <= ALLOWED, axioms
match = re.search(r"'OMA.solution' depends on axioms: \[(.*?)\]",base_text,re.S)
assert match and {s.strip() for s in match[1].split(',')} <= ALLOWED
assert hashes == {p:sha(ROOT/p) for p in sources}, 'Input changed during audit'
receipt = {'verdict':'accepted','scope':'local exact original imports, expanded root statements, baseline and transitive axioms; not an official verdict',
           'checked_at':datetime.now(timezone.utc).isoformat(),'exit_code':0,'lean_toolchain':'leanprover/lean4:v4.33.1',
           'fc_pin':PIN,'input_sha256':hashes,'proof_sha256':hashes['Proof.lean'],'axioms':axioms,
           'baseline':'accepted exact original H2; only allowed axioms','run_dir':str(run_dir)}
(run_dir/'verdict.json').write_text(json.dumps(receipt,indent=2),encoding='utf-8')
(out/'local-exact-verdict.json').write_text(json.dumps(receipt,indent=2),encoding='utf-8')
print(json.dumps(receipt,indent=2))
