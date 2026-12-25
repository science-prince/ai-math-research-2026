"""One guarded next exact V74 case window using independently verified V75 local core. No stock."""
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
verified=d.parent/'h2-next512-adaptive-v61.verified.lean'
old_actual=d.parent/'h2-next512-adaptive-v61.local.actual.json'
manifest=d/'MANIFEST.json'
name='WiderH2AdaptiveDevCore'
old_sha='75c0a06fca8250c77edbf6865f8115038d5530fb7053a4c6eb2204062c1e4808'
next_sha='36fd9afdeba1e7d5051b4dbe7dbec60b5f6e150e59b0e83752921d054264da69'
fixture_sha='4d2ce4a281f1e7276d8aa0628f6bb0bb83047bf2cb4ba5feaabd92e256085499'
core_actual_sha='0344b61d8e1fd839e9cb45f912841cddabb1cdf78b659af99ca20ef23a33ca5d'
bench_actual_sha='d929c14efb17d345f71d87cfb1a2ae18c328d2d4435d272744885bff87701e8a'
cache_sha='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
known_prefix_range=[4501,7220]
known_ledger=d.parent/'h2-verified-prefix-ledger-2720.actual.json'
known_ledger_sha='e42e13ac6684d79585ef91ad6812fe29d2b551983a6917001c896f681a6d85ef'
manifest_sha='cee6b80f5118ff942e2f2967d4e963ef3d25c8deba81a5da9611482b325757a9'
allowed={'propext','Classical.choice','Quot.sound'}
def sha(f):
    h=hashlib.sha256()
    with f.open('rb') as inp:
        for chunk in iter(lambda:inp.read(1<<20),b''):h.update(chunk)
    return h.hexdigest()
def info(f):
    assert f.parent==d and f.is_file() and not f.is_symlink()
    return [f.name,f.stat().st_size,sha(f)]
def free():
    return int(next(x for x in Path('/proc/meminfo').read_text().splitlines()
        if x.startswith('MemAvailable:')).split()[1])
assert sha(manifest)==manifest_sha and sha(verified)==old_sha
m=json.loads(manifest.read_text()); old=json.loads(old_actual.read_text())
assert old['strictClean'] and old['candidateSHA256']==old_sha
assert m['core']==info(d/(name+'.lean'))
candidate=m['fixtures'][2]
assert candidate['scope']==[7221,7732] and candidate['standaloneSHA']==next_sha
standalone=(d.parent/candidate['standaloneSource']).resolve(strict=True)
assert standalone.parent==d.parent and sha(standalone)==next_sha and standalone.stat().st_size==166175
assert candidate['testFile']==['KnownOrNext_7221_7732.lean',13635,fixture_sha]
assert candidate['testFile']==info(d/candidate['testFile'][0])
source=standalone.read_bytes()
start_rows=source.index(b'def rows0 : List Row := [')
end_rows=source.index(b'namespace WiderH2VerifiedChunk',start_rows)
window=source.index(b'namespace WiderH2WindowProd',end_rows)
start_words=window+re.search(rb'^def word[0-9]+ : Nat := ',source[window:],re.M).start()
rows,words=source[start_rows:end_rows],source[start_words:]
assert hashlib.sha256(rows+words).hexdigest()==candidate['literalRowAndWordProofSHA']
assert (d/candidate['testFile'][0]).read_bytes()==(b'import WiderH2AdaptiveDevCore\n\nnamespace WiderResidualBatch\n'
    b'open WiderResidualData\n\n'+rows+b'namespace WiderH2WindowProd\n\n'+words)
assert sha(known_ledger)==known_ledger_sha
core_rec=d/'core.local.actual.json'
core_log=d/'core.local.log'
bench=d/'benchmark.local.actual.json'
assert sha(core_rec)==core_actual_sha and sha(bench)==bench_actual_sha
core_bound=json.loads(core_rec.read_text()); measured=json.loads(bench.read_text())
assert core_bound['trustedLocalOnly'] and core_bound['exit']==0 and core_bound['manifestSHA']==manifest_sha
assert core_bound['source']==m['core'] and core_bound['rawSHA256']==sha(core_log)
assert measured['trustedLocalOnly'] and measured['exit']==0 and measured['guard'] is None
assert measured['rawSHA256']==sha(d/'benchmark.local.log') and measured['trackedCoreActualSHA']==core_actual_sha
assert core_bound['resultingArtifacts']==measured['resultingArtifacts']==[[name+'.olean',6028464,cache_sha]]
for row in core_bound['resultingArtifacts']:assert row==info(d/row[0])
print('PREFLIGHT',json.dumps({'phase':a.phase,'manifestSHA':manifest_sha,'availableKiB':free(),
    'requiredKiB':a.start_kib,'scope':'exact next V74 window, development core only, no stock',
    'candidate':candidate,'cacheSHA':cache_sha,'previousKernelRange':known_prefix_range},sort_keys=True),flush=True)
if a.phase=='preflight':raise SystemExit(0)
if os.environ.get('WIDER_LEAN_LANE_ALLOCATED')!='yes' or free()<a.start_kib:
    raise SystemExit('NO_BUILD_PRECONDITION')
libraries=[d,fc/'.lake/build/lib/lean',*sorted(fc.glob('.lake/packages/*/.lake/build/lib/lean'))]
assert (fc/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean').is_file()
args=[]
target=candidate['testFile'][0]
want={m['knownRequiredFixtureAudit']}
f=d/target
env=dict(os.environ,LEAN_PATH=':'.join(map(str,libraries)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',
    GIT_ALLOW_PROTOCOL='',GIT_NO_LAZY_FETCH='1')
log=d/(a.phase+'.local.log')
actual=d/(a.phase+'.local.actual.json')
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
made=sorted(g for g in d.glob(name+'.olean*') if g.is_file())
arts=[info(g) for g in made]
pre=(q.returncode==0 and stop is None and not diag and want==set(hits) and all(set(h)<=allowed for h in hits.values()))
good=pre and bool(arts) and name+'.olean' in [x[0] for x in arts]
assert arts==core_bound['resultingArtifacts']
known_record={'resultingArtifacts':arts,'source':info(f),'manifestSHA':manifest_sha,
    'phase':a.phase,'scope':'exact next case window, local compiled dev core only; not official H2', 'exit':q.returncode,
    'guard':stop,'trustedLocalOnly':good,'parsedAudits':hits,'diagnostics':diag,'expectedAudits':sorted(want),
    'capKiB':a.cap_kib,'startAvailableKiB':start,'actualPeakRSSKiB':peak,'actualMinAvailableKiB':low,
    'deadlineSec':a.seconds,'elapsedSec':elapsed,'rawSHA256':sha(log),'rawBytes':log.stat().st_size}
known_record.update(caseWindow=candidate['scope'],standaloneSHA=next_sha,
    trackedCoreActualSHA=core_actual_sha,knownWindowBenchmarkActualSHA=bench_actual_sha,
    previousKernelRange=known_prefix_range,previousKernelLedgerSHA=known_ledger_sha,
    strictCachedWindowClean=good,fullRegisteredH2=False)
with actual.open('x') as out:json.dump(known_record,out,sort_keys=True,indent=2);out.write('\n')
print('ACTUAL',json.dumps(known_record,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(actual),flush=True)
print('RAW_TAIL',text[-1800:],flush=True)
raise SystemExit(0 if good else 1)
