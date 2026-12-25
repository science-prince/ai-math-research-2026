"""One exact strict restoration of V75's previously audited local reusable Lean module."""
from hashlib import sha256
from pathlib import Path
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
p=Path(__file__).resolve().parent;root=p.parents[1];fc=root/'toolchain/formal-conjectures';pins=fc/'.lake/packages';bin=root/'toolchain/lean-4.33.1-linux/bin'
d=p/'h2-local-adaptive-core-v75'; name='WiderH2AdaptiveDevCore'; src=d/(name+'.lean')
H='20485ef28cd7e32835c4b043efb72535a082e683316b0d65be181fcaecd0f544'
oldH='0344b61d8e1fd839e9cb45f912841cddabb1cdf78b659af99ca20ef23a33ca5d'
oldBin='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
prior='3c7fdd78149c390c426a9a0b2a54fd65519f5df49ff0ccc16de6f8ba770ff35f'
sha=lambda q:sha256(q.read_bytes()).hexdigest();assert len(src.read_bytes())==152825 and sha(src)==H
assert sha(p/'h2-verified-prefix-ledger-5280.actual.json')==prior
o=d/'core.local.actual.json';assert sha(o)==oldH;old=json.loads(o.read_text())
assert old['exit']==0 and old['trustedLocalOnly'] and old['resultingArtifacts']==[[name+'.olean',6028464,oldBin]]
A=argparse.ArgumentParser();A.add_argument('phase',choices=('preflight','core'));A.add_argument('--cache-actual-sha',required=True);a=A.parse_args()
cache=p/'targeted-v75-cache-v1.actual.json';rawCache=cache.read_bytes();assert sha256(rawCache).hexdigest()==a.cache_actual_sha
c=json.loads(rawCache); assert c['allNamedArtifactsPresent'] and c['exit']==0 and c['guard'] is None and len(c['presentAfter'])==7
assert c['rawSHA256']==sha(p/'targeted-v75-cache-v1.local.log')
assert sha(fc/'lake-manifest.json')==c['pinManifestSHA256']=='c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9'
expected_head='9097e2f90e66d2f6244209cb1c07f7120d17ec53';want=set(old['parsedAudits'])
assert want=={'WiderResidualBatch.allCertified','WiderH2Route.block_sound','WiderH2VerifiedChunk.sound','WiderH2WindowProd.glue'}
allowed={'propext','Classical.choice','Quot.sound'}
libraries=[fc/'.lake/build/lib/lean',*sorted(x for x in pins.glob('*/.lake/build/lib/lean') if x.is_dir())]
E=dict(os.environ,PATH=str(bin)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libraries)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
def head(x):return subprocess.check_output(['git','-C',str(x),'rev-parse','--verify','HEAD'],env=E,text=True,timeout=8).strip()
assert head(fc)==expected_head
pinHeads={r['name']:head(pins/r['name']) for r in json.loads((fc/'lake-manifest.json').read_text())['packages']}
assert pinHeads=={r['name']:r['rev'] for r in json.loads((fc/'lake-manifest.json').read_text())['packages']}
v=subprocess.check_output([str(bin/'lean'),'--version'],env=E,text=True,timeout=8).strip()
assert v.startswith('Lean (version 4.33.1,') and '819816b2' in v
for m,s,h in c['presentAfter']:
 q=pins/'mathlib/.lake/build/lib/lean'/(m.replace('.','/')+'.olean');assert q.stat().st_size==s and sha(q)==h

def free():return int(next(s for s in Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:')).split()[1])
cap=4456448;floor=1572864;startFloor=6291456;deadline=180
print('PREFLIGHT',json.dumps({'source':[src.name,src.stat().st_size,H],'coreHistoricalSHA':oldH,'expectedPriorArtifactSHA':oldBin,'verifiedCacheActualSHA':a.cache_actual_sha,
 'toolchain':v,'availableKiB':free(),'requiredKiB':startFloor,'capKiB':cap,'floorKiB':floor,'deadlineSec':deadline,
 'namedModuleFilePins':c['presentAfter'],'scope':'rebuild previously accepted local core only, no new strict cases or stock'},sort_keys=True),flush=True)
if a.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_RESTORED_CORE_ALLOCATED')=='yes'
binary=d/(name+'.olean');l=d/'core.restored.local.log';j=d/'core.restored.local.actual.json';assert not any(d.glob(name+'.olean*')) and not l.exists() and not j.exists()
start=free();assert start>=startFloor and shutil.disk_usage(d).free>=4*2**30
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(bin/'lean'),'--trust=0','--threads=1','-o',binary.name,src.name]
t=time.monotonic();low=start;peak=0;stop=None
with l.open('xb') as w:
 q=subprocess.Popen(cmd,cwd=d,env=E,stdin=subprocess.DEVNULL,stdout=w,stderr=subprocess.STDOUT,start_new_session=True)
 x=psutil.Process(q.pid)
 while q.poll() is None:
    try: ps=[x,*x.children(recursive=True)]
    except psutil.Error:ps=[]
    rss=0
    for px in ps:
      try:rss+=px.memory_info().rss//1024
      except psutil.Error:pass
    low=min(low,free());peak=max(peak,rss)
    if rss>cap:stop='rss_cap'
    elif low<floor:stop='available_floor'
    elif time.monotonic()-t>=deadline:stop='deadline'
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
r=l.read_text(errors='replace');aud={k:[s.strip() for s in val.split(',') if s.strip()] for k,val in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",r,re.S)}
diag=[x for x in r.splitlines() if re.search(r'\b(warning|error):',x,re.I)]
artifact=[binary.name,binary.stat().st_size,sha(binary)] if binary.is_file() and not binary.is_symlink() else None
ok=q.returncode==0 and stop is None and not diag and set(aud)==want and all(set(x)<=allowed for x in aud.values()) and artifact is not None and sha(src)==H
result={'scope':'exact rebuilt local V75 core only; no flag for official stock or new strict cases','source':[src.name,src.stat().st_size,H],
 'trustedLocalOnly':ok,'exit':q.returncode,'guard':stop,'diagnostics':diag,'parsedAudits':aud,'verifiedCacheActualSHA':a.cache_actual_sha,
 'historicalCoreActualSHA':oldH,'resultingArtifacts':[artifact] if artifact else [],'reproducedPreviousArtifact':bool(artifact and artifact[1:]==[6028464,oldBin]),
 'elapsedSec':round(time.monotonic()-t,3),'actualPeakRSSKiB':peak,'actualMinAvailableKiB':low,'startAvailableKiB':start,
 'rawSHA256':sha(l),'rawBytes':l.stat().st_size,'newCases':0,'priorLedgerSHA':prior}
with j.open('x') as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print('ACTUAL',json.dumps(result,sort_keys=True),flush=True);print('ACTUAL_SHA256',sha(j),flush=True);print('RAW_TAIL',r[-2500:],flush=True)
raise SystemExit(0 if ok else 1)
