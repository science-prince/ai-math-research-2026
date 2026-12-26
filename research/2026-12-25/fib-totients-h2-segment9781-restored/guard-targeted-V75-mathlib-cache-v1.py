"""Bounded official Mathlib artifact fetch for V75 imports only, without Lean proof execution."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
p=Path(__file__).resolve().parent
root=p.parents[1];fc=root/'toolchain/formal-conjectures';pins=fc/'.lake/packages';mb=pins/'mathlib';tool=root/'toolchain/lean-4.33.1-linux/bin'
C=p/'h2-local-adaptive-core-v75/WiderH2AdaptiveDevCore.lean';sha=lambda q:sha256(q.read_bytes()).hexdigest()
assert sha(C)=='20485ef28cd7e32835c4b043efb72535a082e683316b0d65be181fcaecd0f544'
M=[s.strip()[7:] for s in C.read_text().splitlines() if s.startswith('import Mathlib.')]
assert M==['Mathlib.Data.Nat.Totient','Mathlib.Data.Finset.Sort','Mathlib.Algebra.QuadraticAlgebra.Defs',
    'Mathlib.Algebra.CharP.Lemmas','Mathlib.Algebra.Field.ZMod','Mathlib.Data.Nat.Fib.Basic','Mathlib.Data.Nat.Prime.Basic']
manifest=fc/'lake-manifest.json'; assert sha(manifest)=='c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9';data=json.loads(manifest.read_text())
a=argparse.ArgumentParser();a.add_argument('phase',choices=('preflight','get'));a=a.parse_args()
E={k:v for k,v in os.environ.items() if not k.startswith(('MATHLIB_CACHE','LAKE_CACHE','LEAN_PATH')) and k not in ('GITHUB_TOKEN','GH_TOKEN','GIT_CONFIG_COUNT','GIT_CONFIG_PARAMETERS','AZURE_STORAGE_SAS_TOKEN')}
E.update(PATH=str(tool)+':'+E['PATH'], MATHLIB_CACHE_DIR=str(fc/'.lake/wider-v75-official-cache-v1'),
         GIT_TERMINAL_PROMPT='0',GIT_ASKPASS='/bin/false', GIT_CONFIG_GLOBAL='/dev/null',GIT_CONFIG_NOSYSTEM='1',GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
def head(d):return subprocess.check_output(['git','-C',str(d),'rev-parse','--verify','HEAD'],env=E,text=True,timeout=10).strip()
assert head(fc)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
all_heads={x['name']:head(pins/x['name']) for x in data['packages']};assert all_heads=={x['name']:x['rev'] for x in data['packages']}
v=subprocess.check_output([str(tool/'lean'),'--version'],env=E,text=True,timeout=10).strip()
assert v.startswith('Lean (version 4.33.1,') and '819816b2' in v
cap=3*2**20;start_floor=5*2**20;floor=1536*1024;disk_min=5*2**30;deadline=420

def available():
    return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def disk():return shutil.disk_usage(fc).free

def files():
    b=mb/'.lake/build/lib/lean';z=[]
    for m in M:
        q=b/(m.replace('.','/')+'.olean')
        if q.exists() and q.is_file() and q.stat().st_size>0:z.append([m,q.stat().st_size,sha(q)])
    return z
before=files(); print('PREFLIGHT',json.dumps({'toolchain':v,'pinHeads':all_heads,'modules':M,'ready':before,'systemAvailableKiB':available(),
    'diskAvailableBytes':disk(),'deadlineSec':deadline,'RSSCapKiB':cap,'floorKiB':floor,'diskFloorBytes':disk_min,
    'cacheBootstrapOnly':'official Lake cache executable may build its small Cache.Main tooling, not any proof or Mathlib source'},sort_keys=True),flush=True)
if a.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_CACHE_FETCH_ALLOCATED')=='yes' and available()>=start_floor and disk()>=disk_min+2**30
assert len(before)<len(M),'Module artifacts already ready; no additional download'
cache=Path(E['MATHLIB_CACHE_DIR']);cache.mkdir(exist_ok=False);r=p/'targeted-v75-cache-v1.local.log'; j=p/'targeted-v75-cache-v1.actual.json';assert not r.exists() and not j.exists()
args=['lake','exe','cache','get','--repo=leanprover-community/mathlib4','--cache-from=master,legacy',*M]
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',*args]
peak=0;minA=available();minDisk=disk();t=time.monotonic();stop=None;cur=0
with r.open('xb') as fd:
 q=subprocess.Popen(cmd,cwd=fc,env=E,stdin=subprocess.DEVNULL,stdout=fd,stderr=subprocess.STDOUT,start_new_session=True)
 x=psutil.Process(q.pid)
 while q.poll() is None:
    try:desc=[x,*x.children(recursive=True)]
    except psutil.Error:desc=[]
    rss=0
    for y in desc:
      try:rss+=y.memory_info().rss//1024
      except psutil.Error:pass
    peak=max(peak,rss);minA=min(minA,available());minDisk=min(minDisk,disk())
    if rss>cap:stop='rss_cap'
    elif minA<floor:stop='available_floor'
    elif minDisk<disk_min:stop='disk_floor'
    elif time.monotonic()-t>=deadline:stop='deadline'
    if not stop:
      with r.open('rb') as log:log.seek(cur);z=log.read(8192);cur+=len(z)
      if re.search(rb'(HTTP[^\n]*\b429\b|rate.?limit exceeded|too many requests)',z,re.I):stop='provider_rate_limit'
    if stop:
      try:os.killpg(q.pid,signal.SIGTERM)
      except ProcessLookupError:pass
      try:q.wait(timeout=2)
      except subprocess.TimeoutExpired:os.killpg(q.pid,signal.SIGKILL);q.wait(timeout=5)
      break
    time.sleep(.25)
after=files();G= q.returncode==0 and stop is None and len(after)==len(M)
report={'scope':'normal named transitive Mathlib artifact fetch only; no Lean proof/stock verdict','command':args,'exit':q.returncode,
    'guard':stop,'elapsedSec':round(time.monotonic()-t,3),'peakKiB':peak,'minAvailableKiB':minA,'minDiskBytes':minDisk,
    'pinManifestSHA256':sha(manifest),'exactModuleNames':M,'presentBefore':before,'presentAfter':after,
    'allNamedArtifactsPresent':G,'fullMathlibTopLevelOleanPresent':(mb/'.lake/build/lib/lean/Mathlib.olean').is_file(),
    'rawSHA256':sha(r)}
with j.open('x') as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print('ACTUAL',json.dumps(report,sort_keys=True),flush=True);print('RAW_TAIL',r.read_text(errors='replace')[-2200:],flush=True)
raise SystemExit(0 if G else 1)
