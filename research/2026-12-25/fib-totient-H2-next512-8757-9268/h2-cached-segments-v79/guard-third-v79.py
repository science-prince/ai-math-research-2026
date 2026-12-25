"""One guarded third V79 exact window export using independently verified V75 local core. No stock."""
import argparse,hashlib,json,os,re,signal,subprocess,time
from pathlib import Path
import psutil

p=argparse.ArgumentParser()
p.add_argument('phase',choices=('next','preflight'))
p.add_argument('--toolchain',required=True,type=Path)
p.add_argument('--start-kib',type=int,default=6291456)
p.add_argument('--cap-kib',type=int,default=4456448)
p.add_argument('--floor-kib',type=int,default=1572864)
p.add_argument('--seconds',type=int,default=180)
a=p.parse_args()
assert a.start_kib>=6291456 and 0<a.cap_kib<=4456448 and a.floor_kib>=1572864 and 0<a.seconds<=180
d=Path(__file__).resolve().parent
tool=a.toolchain.resolve(strict=True)
fc=tool/'formal-conjectures'
cache=d.parent/'h2-local-adaptive-core-v75'
manifest=d/'MANIFEST.json'
name='WiderH2AdaptiveDevCore'
seg='WiderH2Segment8757'
manifest_sha='f1eed047b9fcc4dd66dad522ab2e7478eaf06d804a2c92397d89118c34130d23'
fixture_sha='67ff00ec2e5b03bd097047298216379d8d49b3c241f14b36390625f845cceee5'
core_actual_sha='0344b61d8e1fd839e9cb45f912841cddabb1cdf78b659af99ca20ef23a33ca5d'
core_file_sha='20485ef28cd7e32835c4b043efb72535a082e683316b0d65be181fcaecd0f544'
cache_sha='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
known_prefix_range=[4501,8756]
known_ledger=d.parent/'h2-verified-prefix-ledger-4256.actual.json'
known_ledger_sha='a7d2a1981b6ad65892813185b20588944b1aeea7d126863aca20ee44afd4eab6'
static_log=d/'audit-next-v79-inputs-2.raw.log'
static_sha='7397d760dc001bea4e9d1752843e7ea99c02b7427592ffd48a4d2b6b0c10a6ae'
allowed={'propext','Classical.choice','Quot.sound'}
def sha(f):
    h=hashlib.sha256()
    with f.open('rb') as inp:
        for chunk in iter(lambda:inp.read(1<<20),b''):h.update(chunk)
    return h.hexdigest()
def info(f):
    assert f.parent in {d,cache} and f.is_file() and not f.is_symlink()
    return [f.name,f.stat().st_size,sha(f)]
def free():
    return int(next(x for x in Path('/proc/meminfo').read_text().splitlines()
        if x.startswith('MemAvailable:')).split()[1])
assert sha(manifest)==manifest_sha and sha(known_ledger)==known_ledger_sha
m=json.loads(manifest.read_text()); candidate=m['segments'][2]
assert m['coreSourceSHA256']==core_file_sha and sha(cache/(name+'.lean'))==core_file_sha
assert candidate['range']==[8757,9268] and candidate['notCompiled'] and candidate['audit']==seg+'.covered'
assert candidate['source']==[seg+'.lean',12495,fixture_sha] and candidate['source']==info(d/candidate['source'][0])
textsrc=(d/candidate['source'][0]).read_text(); assert textsrc.startswith('import WiderH2AdaptiveDevCore\n')
assert f'namespace {seg}\n' in textsrc and 'theorem covered : Claim 8757 9268 :=' in textsrc
assert sha(static_log)==static_sha and json.loads(static_log.read_text())['sourceSHA256']==fixture_sha
assert json.loads(static_log.read_text())['markerGroups']==candidate['markerGroups']
core_rec=cache/'core.local.actual.json';core_log=cache/'core.local.log'
assert sha(core_rec)==core_actual_sha
core_bound=json.loads(core_rec.read_text())
assert core_bound['trustedLocalOnly'] and core_bound['exit']==0 and core_bound['guard'] is None
assert core_bound['source']==info(cache/(name+'.lean')) and core_bound['rawSHA256']==sha(core_log)
assert core_bound['resultingArtifacts']==[[name+'.olean',6028464,cache_sha]]
for row in core_bound['resultingArtifacts']:assert row==info(cache/row[0])
previous_act=d/'second-next.local.actual.json'
previous_actual_sha='7c27d560097314ef652b9486ff010df634e68801a080e2ec236492381e46cdad'
assert sha(previous_act)==previous_actual_sha
previous=json.loads(previous_act.read_text())
assert previous['strictCachedWindowClean'] and previous['exit']==0 and previous['guard'] is None
assert previous['caseWindow']==[8245,8756] and previous['rawSHA256']==sha(d/'second-next.local.log')
assert previous['resultingArtifacts']==[['WiderH2Segment8245.olean',741784,
  '1256353956587b6fdce126c44db382b4f38e42fa48657a4c58866545dfe0ee68']]
for row in previous['resultingArtifacts']:assert row==info(d/row[0])
print('PREFLIGHT',json.dumps({'phase':a.phase,'manifestSHA':manifest_sha,'availableKiB':free(),
    'requiredKiB':a.start_kib,'scope':'third distinct V79 verified-core window, no stock',
    'candidate':candidate,'cacheSHA':cache_sha,'previousKernelRange':known_prefix_range},sort_keys=True),flush=True)
if a.phase=='preflight':raise SystemExit(0)
if os.environ.get('WIDER_LEAN_LANE_ALLOCATED')!='yes' or free()<a.start_kib:
    raise SystemExit('NO_BUILD_PRECONDITION')
libraries=[cache,d,fc/'.lake/build/lib/lean',*sorted(fc.glob('.lake/packages/*/.lake/build/lib/lean'))]
assert (fc/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean').is_file()
args=['-o',seg+'.olean'];assert not any(d.glob(seg+'.olean*'))
target=candidate['source'][0]
want={candidate['audit']}
f=d/target
env=dict(os.environ,LEAN_PATH=':'.join(map(str,libraries)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',
    GIT_ALLOW_PROTOCOL='',GIT_NO_LAZY_FETCH='1')
log=d/('third-'+a.phase+'.local.log')
actual=d/('third-'+a.phase+'.local.actual.json')
assert not log.exists() and not actual.exists()
cpu=min(os.sched_getaffinity(0))
cmd=['nice','-n','19','taskset','-c',str(cpu),'stdbuf','-oL','-eL',
    str(tool/'lean-4.33.1-linux/bin/lean'),'--trust=0','--threads=1',*args,target]
start=free()
if start<a.start_kib:raise SystemExit('NO_BUILD_PREFLIGHT')
t=time.monotonic();peak=0;low=start;stop=None
with log.open('xb') as out:
    q=subprocess.Popen(cmd,cwd=d,env=env,stdin=subprocess.DEVNULL,stdout=out,stderr=subprocess.STDOUT,
        start_new_session=True)
    px=psutil.Process(q.pid)
    while q.poll() is None:
        try: group=[px,*px.children(recursive=True)]
        except psutil.Error:group=[]
        rss=0
        for proc in group:
            try:rss+=proc.memory_info().rss//1024
            except psutil.Error:pass
        peak=max(peak,rss);low=min(low,free())
        if rss>a.cap_kib:stop='rss_cap'
        elif low<a.floor_kib:stop='available_floor'
        elif time.monotonic()-t>=a.seconds:stop='deadline'
        if stop:
            try:os.killpg(q.pid,signal.SIGTERM)
            except ProcessLookupError:pass
            try:q.wait(timeout=2)
            except subprocess.TimeoutExpired:
                try:os.killpg(q.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                q.wait(timeout=5)
            break
        time.sleep(.2)
elapsed=round(time.monotonic()-t,3)
text=log.read_text(errors='replace')
hits={}
for k,v in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text,re.S):
    assert k not in hits,k
    hits[k]=[x.strip() for x in v.split(',') if x.strip()]
for k in re.findall(r"'([^']+)' does not depend on any axioms",text):
    assert k not in hits,k
    hits[k]=[]
diag=[x for x in text.splitlines() if re.search(r'\b(warning|error):',x,re.I)]
made=sorted(g for g in d.glob(seg+'.olean*') if g.is_file())
arts=[info(g) for g in made]
pre=(q.returncode==0 and stop is None and not diag and want==set(hits) and all(set(h)<=allowed for h in hits.values()))
good=pre and bool(arts) and seg+'.olean' in [x[0] for x in arts]
assert [info(cache/row[0]) for row in core_bound['resultingArtifacts']]==core_bound['resultingArtifacts']
known_record={'resultingArtifacts':arts,'source':info(f),'manifestSHA':manifest_sha,
    'phase':a.phase,'scope':'exact new V79 local module and reusable trusted import, not official H2', 'exit':q.returncode,
    'guard':stop,'trustedLocalOnly':good,'parsedAudits':hits,'diagnostics':diag,'expectedAudits':sorted(want),
    'capKiB':a.cap_kib,'startAvailableKiB':start,'actualPeakRSSKiB':peak,'actualMinAvailableKiB':low,
    'deadlineSec':a.seconds,'elapsedSec':elapsed,'rawSHA256':sha(log),'rawBytes':log.stat().st_size}
known_record.update(caseWindow=candidate['range'],trackedCoreActualSHA=core_actual_sha,
    trackedCoreArtifact=core_bound['resultingArtifacts'][0],independentStaticAuditSHA=static_sha,
    previousKernelRange=known_prefix_range,previousKernelLedgerSHA=known_ledger_sha,
    strictCachedWindowClean=good,fullRegisteredH2=False,previousLocalModuleActualSHA=previous_actual_sha)
with actual.open('x') as out:json.dump(known_record,out,sort_keys=True,indent=2);out.write('\n')
print('ACTUAL',json.dumps(known_record,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(actual),flush=True)
print('RAW_TAIL',text[-1800:],flush=True)
raise SystemExit(0 if good else 1)
