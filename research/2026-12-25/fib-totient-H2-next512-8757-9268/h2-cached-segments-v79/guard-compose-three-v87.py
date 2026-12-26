"""One guarded composition of three already individually verified local proof modules. No new case or stock."""
import argparse,hashlib,json,os,re,signal,subprocess,time
from pathlib import Path
import psutil

p=argparse.ArgumentParser()
p.add_argument('phase',choices=('compose','preflight'))
p.add_argument('--toolchain',required=True,type=Path)
p.add_argument('--start-kib',type=int,default=6291456)
p.add_argument('--cap-kib',type=int,default=4456448)
p.add_argument('--floor-kib',type=int,default=1572864)
p.add_argument('--seconds',type=int,default=60)
a=p.parse_args()
assert a.start_kib>=6291456 and 0<a.cap_kib<=4456448 and a.floor_kib>=1572864 and 0<a.seconds<=60
d=Path(__file__).resolve().parent
tool=a.toolchain.resolve(strict=True)
fc=tool/'formal-conjectures'
cache=d.parent/'h2-local-adaptive-core-v75'
name='WiderH2AdaptiveDevCore'
core_actual_sha='0344b61d8e1fd839e9cb45f912841cddabb1cdf78b659af99ca20ef23a33ca5d'
cache_sha='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
known_prefix_range=[4501,9268]
known_ledger=d.parent/'h2-verified-prefix-ledger-4768.actual.json'
known_ledger_sha='f4f0e5b0d4e729b729786ee56483f563841edd5ae8ba2b8cb02a70ccfaf39055'
target='WiderH2ComposeFirstThreeV87.lean'; source_sha='b11affe37119227ff70e932f8c3ced13a95aef6c1209861d7860eacedc8c9551'; source_size=421
exactModules=[
    ('next.local', [7733,8244], ['WiderH2Segment7733.lean',13716,'71824d650c38380d2044a25e0667fbe9001d7cbf5e8f5099ccbccf48738979d6'],
      ['WiderH2Segment7733.olean',812536,'82ae0647604b1509f43a397e79055f3344a2d640f7e72b50d4269cee683a0ac8'],
      '18f23bc029170c15d6a2607e9288fcfb614a3418cf31b74515664ba5dd987140'),
    ('second-next.local', [8245,8756], ['WiderH2Segment8245.lean',14348,'61ba403b74ff2aa09173528ebbcb0bd8127f99b84a39c6d2b703eb736c464a65'],
      ['WiderH2Segment8245.olean',741784,'1256353956587b6fdce126c44db382b4f38e42fa48657a4c58866545dfe0ee68'],
      '7c27d560097314ef652b9486ff010df634e68801a080e2ec236492381e46cdad'),
    ('third-next.local', [8757,9268], ['WiderH2Segment8757.lean',12495,'67ff00ec2e5b03bd097047298216379d8d49b3c241f14b36390625f845cceee5'],
      ['WiderH2Segment8757.olean',735568,'baa1fc3ae66fcdfe3d14225976695b6d46f7f9596738de9376357586d863ff4a'],
      '0f4b2a1888648028389ae014dd88de05edef162bb970fe7867b8aca1d250d593')]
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
assert sha(known_ledger)==known_ledger_sha
ledger=json.loads(known_ledger.read_text());assert ledger['range']==known_prefix_range and ledger['total']==4768
assert info(d/target)==[target,source_size,source_sha]
core_rec=cache/'core.local.actual.json';core_log=cache/'core.local.log'
assert sha(core_rec)==core_actual_sha
core_bound=json.loads(core_rec.read_text())
assert core_bound['trustedLocalOnly'] and core_bound['exit']==0 and core_bound['guard'] is None
assert core_bound['rawSHA256']==sha(core_log)
assert core_bound['resultingArtifacts']==[[name+'.olean',6028464,cache_sha]]
for row in core_bound['resultingArtifacts']:assert row==info(cache/row[0])
inputModules=[]
for stem,interval,source,artifact,H in exactModules:
    j=d/(stem+'.actual.json');l=d/(stem+'.log');assert sha(j)==H
    k=json.loads(j.read_text());audit=source[0].split('.')[0]+'.covered'
    assert k['exit']==0 and k['strictCachedWindowClean'] and k['guard'] is None and not k['diagnostics']
    assert k['resultingArtifacts']==[artifact] and k['source']==source and k['caseWindow']==interval
    assert k['parsedAudits']=={audit:['propext','Classical.choice','Quot.sound']} and k['rawSHA256']==sha(l)
    assert k['trackedCoreActualSHA']==core_actual_sha and k['trackedCoreArtifact']==core_bound['resultingArtifacts'][0]
    assert source==info(d/source[0]) and artifact==info(d/artifact[0])
    assert l.read_text()==f"'{audit}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
    inputModules.append({'range':interval,'actualSHA256':H,'artifact':artifact,'source':source})
assert all(a['interval']==b['range'] and a['compiledArtifact']==b['artifact'] for a,b in zip(ledger['evidence'][-3:],inputModules))
print('PREFLIGHT',json.dumps({'phase':a.phase,'availableKiB':free(),'requiredKiB':a.start_kib,
    'scope':'compose only existing three verified modules, no new cases', 'source':info(d/target),
    'inputModules':inputModules,'cacheSHA':cache_sha,'previousKernelRange':known_prefix_range},sort_keys=True),flush=True)
if a.phase=='preflight':raise SystemExit(0)
if os.environ.get('WIDER_LEAN_LANE_ALLOCATED')!='yes' or free()<a.start_kib:
    raise SystemExit('NO_BUILD_PRECONDITION')
libraries=[cache,d,fc/'.lake/build/lib/lean',*sorted(fc.glob('.lake/packages/*/.lake/build/lib/lean'))]
assert (fc/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean').is_file()
args=[]
want={'WiderH2ComposedV87.covered'}
f=d/target
env=dict(os.environ,LEAN_PATH=':'.join(map(str,libraries)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',
    GIT_ALLOW_PROTOCOL='',GIT_NO_LAZY_FETCH='1')
log=d/'compose-three.local.log'
actual=d/'compose-three.local.actual.json'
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
pre=(q.returncode==0 and stop is None and not diag and want==set(hits) and all(set(h)<=allowed for h in hits.values()))
assert [info(cache/row[0]) for row in core_bound['resultingArtifacts']]==core_bound['resultingArtifacts']
for rec in inputModules:assert info(d/rec['artifact'][0])==rec['artifact']
assert info(f)==[target,source_size,source_sha]
known_record={'source':info(f),'phase':a.phase,'scope':'composition of previously proved cases only, not official H2',
    'exit':q.returncode,'guard':stop,'strictClean':pre,'parsedAudits':hits,'diagnostics':diag,'expectedAudits':sorted(want),
    'capKiB':a.cap_kib,'startAvailableKiB':start,'actualPeakRSSKiB':peak,'actualMinAvailableKiB':low,
    'deadlineSec':a.seconds,'elapsedSec':elapsed,'rawSHA256':sha(log),'rawBytes':log.stat().st_size,
    'caseWindow':[7733,9268],'priorTotal':4768,'newCases':0,'previousKernelLedgerSHA':known_ledger_sha,
    'trackedCoreActualSHA':core_actual_sha,'trackedCoreArtifact':core_bound['resultingArtifacts'][0],
    'compiledInputs':inputModules,'fullRegisteredH2':False}
with actual.open('x') as out:json.dump(known_record,out,sort_keys=True,indent=2);out.write('\n')
print('ACTUAL',json.dumps(known_record,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(actual),flush=True)
print('RAW_TAIL',text[-1800:],flush=True)
raise SystemExit(0 if pre else 1)
