"""Isolated exact Left to Solve local/remote recheck; never configure or submit to GitHub."""
import argparse, hashlib, json, os, re, shutil, signal, subprocess, sys, time
from pathlib import Path

P=Path(__file__).resolve().parent
A=argparse.ArgumentParser()
A.add_argument('action',choices=['preflight','lint','stage','warm-next','stock'])
A.add_argument('--workspace',required=True,type=Path)
A.add_argument('--toolchain-bin',required=True,type=Path)
A.add_argument('--allocated',choices=['lint','stage','warm-next','stock'])
args=A.parse_args()
pb=(P/'PINS.json').read_bytes()
assert hashlib.sha256(pb).hexdigest()=='65bd72f7b0fad2ad923d277ec5b1ef50348d9e1dc262dc369055bd66d70804ac'
plan=json.loads(pb)
W=args.workspace.resolve(strict=True)
R=W/'open-math-agents'; F=W/'formal-conjectures'; L=W/'stock-evidence'
assert W!=P and W!=Path('/'); assert R.is_dir() and F.is_dir() and not R.is_symlink() and not F.is_symlink()
T=args.toolchain_bin.resolve(strict=True)
assert T.is_dir() and (T/'lean').is_file() and (T/'lake').is_file()
assert (T/'lean').resolve().parent==T and (T/'lake').resolve().parent==T
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
gitblob=lambda p:hashlib.sha1(f'blob {p.stat().st_size}\0'.encode()+p.read_bytes()).hexdigest()
env={k:os.environ[k] for k in ('PATH','LANG','LC_ALL','TZ') if k in os.environ}
env.update(HOME=str(W/'credential-free-home'),PATH=str(T)+':'+env.get('PATH','/usr/bin:/bin'),
           GIT_TERMINAL_PROMPT='0',GIT_CONFIG_NOSYSTEM='1',GIT_CONFIG_GLOBAL='/dev/null',
           OMA_FC=str(F),OMA_LINT_MERGED='1',OMA_LINT_BASE=plan['officialMain'],OMA_CHECK_GIT_SOURCE='1',
           GIT_ALLOW_PROTOCOL='',GIT_NO_LAZY_FETCH='1',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
assert not (W/'credential-free-home').is_symlink()
def capture(cmd,cwd,seconds=10):
    return subprocess.check_output(cmd,cwd=cwd,env=env,text=True,timeout=seconds).strip()
def git(repo,*arg):return capture(['git',*arg],repo)
assert git(R,'rev-parse','--verify','HEAD')==plan['officialMain']
assert git(F,'rev-parse','--verify','HEAD')==plan['formalConjecturesHead']
helper=P/'sparse_checkout.py'
assert sha(helper)=='5b389f712c9aae592709879d1de77ee58f8d96dee58f84e851b5e6712d418712'
tree=json.loads(capture([sys.executable,str(helper),'verify','--workspace',str(W)],W,120))
assert tree['officialMain']==plan['officialMain'] and tree['formalConjecturesHead']==plan['formalConjecturesHead']
assert tree['gitNoNetworkDuringInventory'] and tree['officialCheckerGitSourceMode']
assert len(tree['files'])==tree['count']
K=F/'.lake/packages'
packages=plan['lakeDependencyRevisions']
available={}
for name,revision in sorted(packages.items()):
    d=K/name
    if d.is_dir():
        assert not d.is_symlink() and git(d,'rev-parse','--verify','HEAD')==revision, name
        available[name]=revision
if args.action not in ('preflight','lint'):
    assert available==packages, 'Pinned upstream dependency closure not present'
assert git(R,'status','--porcelain','--untracked-files=no')==''
assert sha(F/'lake-manifest.json')==plan['formalConjecturesLakeManifestSHA']
tool=capture([str(T/'lean'),'--version'],F)
assert tool.startswith('Lean (version 4.33.1,') and plan['leanCommit'] in tool
defs=[(x['path'],x['gitBlob'],x['sha256']) for x in plan['ancestors']+plan['checkerSource']]
defs.append(('data/catalog.json',plan['catalogGitBlob'],None))
for name,g,sha256 in defs:
    p=R/name;assert p.is_file() and not p.is_symlink(),name
    assert git(R,'rev-parse','HEAD:'+name)==g and gitblob(p)==g,name
    if sha256:assert sha(p)==sha256,name
assert json.loads((R/'data/catalog.json').read_bytes())['meta']['upstreamCommit']==plan['formalConjecturesHead']
S=P.parent/plan['packageRelativeCandidate']
assert S.stat().st_size==plan['candidate'][1] and sha(S)==plan['candidate'][2]
candidate=R/plan['candidate'][0]
assert not candidate.is_symlink()
candidate_on_main=git(R,'--literal-pathspecs','ls-tree','-z','--name-only','HEAD','--',plan['candidate'][0])
assert not candidate_on_main,'Candidate path occupied in pinned main'
if candidate.exists():assert sha(candidate)==plan['candidate'][2],'Candidate bytes unexpectedly changed'
ML=F/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean'
assert len(plan['ancestors'])==11
def mem():return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def receipt(index):return L/('ancestor-%02d.actual.json' % index)
def modpath(module):
    return F/'.lake/build/lib/lean'/Path(*module.split('.'))
def staged(name):
    lib,mod=name.split('.',1)
    return F/lib/(mod+'.lean')
def inventory(module):
    b=modpath(module);out=[]
    for suffix in ('.olean','.olean.private','.olean.server','.ilean','.ir','.trace'):
        p=Path(str(b)+suffix)
        if p.is_file() and not p.is_symlink():
            out.append([str(p.relative_to(F)),p.stat().st_size,sha(p)])
    return out
# Reuse only completed, pinned, unmodified ancestor build receipts in order.
warm=0
for i,z in enumerate(plan['ancestors'],1):
    p=receipt(i)
    if not p.exists():break
    j=json.loads(p.read_text())
    assert j['exactWarmAncestorVerified'] and j['exit']==0 and j['guard'] is None
    assert j['officialMain']==plan['officialMain'] and j['ancestorModule']==z['module']
    assert j['publicExactSelectedTreeSHA']==tree['selectedTreeDigest'] and j['officialCheckerGitSourceMode']
    assert j['sourceSHA']==z['sha256'] and sha(staged(z['module']))==z['sha256']
    assert j['artifacts']==inventory(z['module'])
    log=L/j['logFile'];assert sha(log)==j['logSHA']
    warm=i
# Keep setup semantically byte-identical to the official configure_library() function.
lf=F/'lakefile.toml'
original=subprocess.check_output(['git','show','HEAD:lakefile.toml'],cwd=F,env=env).decode()
opts='leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }'
expected=original
for lib in ('OMAReductions','OMAStatements'):
    globs=f'globs = ["{lib}.+"]'
    assert f'name = "{lib}"' not in expected
    expected+=f'\n[[lean_lib]]\nname = "{lib}"\n{globs}\n{opts}\n'
assert lf.read_text() in (original,expected),'Unexpected Lake options: stop rather than change them'
print(json.dumps({'mode':args.action,'officialMain':plan['officialMain'],'candidateSHA':plan['candidate'][2],'pinnedLean':tool,
   'pinnedUpstream':plan['formalConjecturesHead'],'availableKiB':mem(),'freeDiskBytes':shutil.disk_usage(W).free,
   'fullMathlibRootPresent':ML.exists(),'verifiedWarmAncestors':warm,'totalAncestors':11,
   'publicExactSelectedCount':tree['count'],'publicExactSelectedTreeSHA':tree['selectedTreeDigest'],
   'pinnedLakeDependenciesPresent':len(available),'pinnedLakeDependenciesExpected':len(packages),
   'lintBaseEnabled':True,'officialCheckerGitSourceMode':True,
   'limits':{'startKiB':11534336,'floorKiB':2097152,'capKiB':9437184,'stageSec':60,'warmOneSec':900,'stockOuterSec':3300}},sort_keys=True),flush=True)
if args.action=='preflight':raise SystemExit(0)
assert args.allocated==args.action,'Run only the explicitly allocated action'
assert not L.is_symlink()
(W/'credential-free-home').mkdir(exist_ok=True)
L.mkdir(exist_ok=True)
candidate.parent.mkdir(exist_ok=True)
if not candidate.exists():candidate.open('xb').write(S.read_bytes())
assert sha(candidate)==plan['candidate'][2]
# All subprocess runs are independent bounded actions; no network calls or retries here.
def run(label,cmd,cwd,seconds,cap=9437184, floor=2097152, start=11534336):
    log=L/(label+'.raw.log')
    assert not log.exists() and not (L/(label+'.actual.json')).exists(), 'No automatic retry'
    assert shutil.disk_usage(W).free >= 4*2**30
    initial=mem();assert initial>=start
    cores=os.sched_getaffinity(0); assert cores
    argv=['nice','-n','19','taskset','-c',str(min(cores)),*cmd]
    # psutil is normally preinstalled in Colab; if missing, stop and restore normal environment.
    import psutil
    t=time.monotonic();total_peak=0;low=initial;stop=None
    with log.open('xb') as out:
        p=subprocess.Popen(argv,cwd=cwd,env=env,stdout=out,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,start_new_session=True)
        x=psutil.Process(p.pid)
        while p.poll() is None:
            try: processes=[x,*x.children(recursive=True)]
            except psutil.Error: processes=[]
            rss=0
            for u in processes:
                try:rss+=u.memory_info().rss//1024
                except psutil.Error:pass
            total_peak=max(total_peak,rss);low=min(low,mem())
            if rss>cap:stop='rss_cap'
            elif low<floor:stop='available_floor'
            elif time.monotonic()-t>=seconds:stop='outer_deadline'
            if stop:
                try:os.killpg(p.pid,signal.SIGTERM)
                except ProcessLookupError:pass
                try:p.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    try:os.killpg(p.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    p.wait(timeout=8)
                break
            time.sleep(.3)
    r=dict(officialMain=plan['officialMain'],formalConjecturesHead=plan['formalConjecturesHead'],
           candidateSHA=plan['candidate'][2],exit=p.returncode,guard=stop,
           publicExactSelectedTreeSHA=tree['selectedTreeDigest'],lintBaseEnabled=True,officialCheckerGitSourceMode=True,
           wallSec=round(time.monotonic()-t,3),peakRSSKiB=total_peak,availableStartKiB=initial,
           minAvailableKiB=low,capKiB=cap,floorKiB=floor,outerDeadlineSec=seconds,
           logFile=log.name,logSHA=sha(log),logBytes=log.stat().st_size)
    return r,log
def save(label,result):
    out=L/(label+'.actual.json');out.open('x').write(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print('ACTUAL',json.dumps(result,sort_keys=True),flush=True)
    raise SystemExit(0 if result.get('strictOk') else 1)
if args.action=='lint':
    r,log=run('static-lint',['python3','-I','tools/lint.py',plan['candidate'][0],'data/catalog.json'],R,60,cap=1048576, floor=1572864,start=3145728)
    try:v=json.loads(log.read_text())
    except (ValueError,UnicodeError):v={}
    h=v.get('hypotheses',[])
    assert plan['expectedHypothesisCount']==4 and len(plan['expectedHypothesisNormalizedSHA'])==4
    normalized=[hashlib.sha256(' '.join(s.split()).encode()).hexdigest() for s in h] if all(isinstance(s,str) for s in h) else []
    expected=(v.get('theorem')==plan['candidateTheorem'] and v.get('target')==plan['candidateTarget']
              and len(h)==plan['expectedHypothesisCount'] and normalized==plan['expectedHypothesisNormalizedSHA'])
    r.update(exactHypothesisNormalizedSHA=normalized)
    r.update(lint=v,strictOk=r['exit']==0 and not r['guard'] and v.get('ok') is True and expected,stockVerified=False)
    save('static-lint',r)
# Remote stage and all subsequent work need normal full Mathlib and enough headroom.
assert ML.is_file() and ML.stat().st_size>0,'Do not run incomplete official cache'
assert (L/'static-lint.actual.json').is_file()
ls=json.loads((L/'static-lint.actual.json').read_bytes())
assert ls['strictOk'] and ls['candidateSHA']==plan['candidate'][2] and sha(L/ls['logFile'])==ls['logSHA']
assert ls['publicExactSelectedTreeSHA']==tree['selectedTreeDigest'] and ls['lintBaseEnabled']
final_module=plan['ancestors'][-1]['module'];assert ls['lint']['imports']==final_module
if args.action=='stage':
    assert not (L/'stage.raw.log').exists() and warm==0
    assert mem()>=11534336 and shutil.disk_usage(W).free>=4*2**30
    # This is exactly the idempotent library options block generated by official check.sh.
    if lf.read_text()!=expected:lf.write_text(expected)
    for lib in ('OMAReductions','OMAStatements'):(F/lib).mkdir(exist_ok=True)
    r,log=run('stage',[str(T/'lean'),'--run',str(R/'tools/oma_stage.lean'),str(R),final_module,'--git'],F,60)
    verified=all(staged(z['module']).is_file() and sha(staged(z['module']))==z['sha256'] for z in plan['ancestors'])
    r.update(exactSourceClosure=verified,stockVerified=False)
    if r['exit']==0 and not r['guard'] and verified:
        t,lg=run('merged-lint',['python3','-I',str(R/'tools/lint.py'),'--merged',str(F),final_module],F,120,cap=1572864,floor=2097152,start=6291456)
        g=t['exit']==0 and t['guard'] is None
        (L/'merged-lint.actual.json').open('x').write(json.dumps(dict(t,strictOk=g),indent=2,sort_keys=True)+'\n')
        r['strictOk']=g;r['mergedLintSHA']=sha(L/'merged-lint.actual.json')
    save('stage',r)
prep=json.loads((L/'stage.actual.json').read_bytes())
ml=json.loads((L/'merged-lint.actual.json').read_bytes())
assert prep['strictOk'] and prep['exactSourceClosure'] and prep['mergedLintSHA']==sha(L/'merged-lint.actual.json')
assert ml['strictOk'] and sha(L/prep['logFile'])==prep['logSHA'] and sha(L/ml['logFile'])==ml['logSHA']
assert lf.read_text()==expected
assert all(staged(z['module']).is_file() and sha(staged(z['module']))==z['sha256'] for z in plan['ancestors'])
if args.action=='warm-next':
    assert warm<11
    z=plan['ancestors'][warm];module=z['module'];label='ancestor-%02d'%(warm+1)
    pre=inventory(module)
    assert not pre,'Existing unverified artifact: stop for review; do not trust or remove it'
    t,lg=run(label,[str(T/'lake'),'build',module],F,900)
    after=inventory(module)
    valid=t['exit']==0 and not t['guard'] and any(x[0].endswith('.olean') for x in after) and any(x[0].endswith('.trace') for x in after)
    t.update(ancestorModule=module,sourceSHA=z['sha256'],artifacts=after,exactWarmAncestorVerified=valid,
             strictOk=valid,stockVerified=False,warmCountAfter=warm+int(valid))
    save(label,t)
assert args.action=='stock' and warm==11
for x in plan['checkerSource']:assert gitblob(R/x['path'])==x['gitBlob']
V=L/'official-verdict.actual.json'
assert not V.exists()
r,log=run('official-stock',['bash','tools/check.sh',plan['candidate'][0],str(V)],R,3300)
try:verdict=json.loads(V.read_bytes())
except (FileNotFoundError,ValueError,UnicodeError):verdict=None
ok=(r['exit']==0 and not r['guard'] and verdict and verdict.get('verdict')=='accepted'
    and verdict.get('theorem')==plan['candidateTheorem'] and verdict.get('target')==plan['candidateTarget']
    and verdict.get('reason')=='kernel accepted; axioms within propext, Classical.choice, Quot.sound'
    and any(x.strip()=='OMA guard: ok' for x in verdict.get('log','').splitlines())
    and 'Selective library staging fell back' not in log.read_text(errors='replace')
    and 'already-proved rules were skipped' not in log.read_text(errors='replace')
    and sha(candidate)==plan['candidate'][2])
r.update(verdict=verdict,verdictSHA=sha(V) if V.is_file() else None,checkedAncestorCount=warm,strictOk=bool(ok),stockVerified=bool(ok))
save('official-stock',r)
