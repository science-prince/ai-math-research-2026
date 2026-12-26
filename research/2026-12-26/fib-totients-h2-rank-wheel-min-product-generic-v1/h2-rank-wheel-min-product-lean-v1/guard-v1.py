"""One small strict Lean test of the generic rank-wheel product lemma."""
from hashlib import sha256
from pathlib import Path
import json,os,psutil,re,shutil,signal,subprocess,time
D=Path(__file__).resolve().parent
B=D.parent
R=B.parents[1]
C=B/'h2-local-adaptive-core-v75'
F=R/'toolchain/formal-conjectures'
T=R/'toolchain/lean-4.33.1-linux/bin'
K=F/'.lake/packages'
S=D/'WiderRankWheelProductV1.lean'
CB=C/'WiderH2AdaptiveDevCore.olean'
A=C/'core.restored.local.actual.json'
srcSHA='5f5c7f525e8b0dd0851ee820f0417682e603efbc5fd2326fcc7c65537897d370'
coreSHA='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
coreActual='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
v31='302b2e24fae56beade844cd0f11f9a713f1bacb13f92a2315d925f683494b4d3'
want={'WiderRankWheelProductV1.'+s for s in ('outside_card_le_missing','eulerWeight_mono','eulerWeight_nonneg','eulerWeight_le_one','tail_euler_from_card','tail_euler_from_product')}
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):
    assert p.is_file() and not p.is_symlink() and sha(p)==h,p.name
    return p
pin(S,srcSHA);pin(CB,coreSHA);pin(A,coreActual)
core=json.loads(A.read_bytes())
assert core['exit']==0 and core['trustedLocalOnly'] and core['reproducedPreviousArtifact'] and core['guard'] is None
assert core['resultingArtifacts'][0]==[CB.name,6028464,coreSHA]
whole=json.loads(pin(B/'h2-cached-segments-v79/eighteenth-restored.local.actual.json',v31).read_bytes())
assert whole['caseWindow']==[16437,16948] and whole['exit']==0 and whole['trustedLocalOnly'] and whole['guard'] is None
def mem():return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def leanPresent():
    for p in psutil.process_iter(['name','memory_info']):
        try:
            name=p.info['name'] or ''
            mi=p.info['memory_info']
            if name.startswith(('lean','lake')) and mi and mi.rss>500000*1024:return True
        except psutil.Error:pass
    return False
paths=[C,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())]
env=dict(os.environ,PATH=str(T)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,paths)),
         GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
ver=subprocess.check_output([str(T/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert ver.startswith('Lean (version 4.33.1,') and '819816b2' in ver
cap,floor,ready,limit=3670016,1572864,6291456,65
print('PREFLIGHT',json.dumps(dict(source=[S.name,S.stat().st_size,srcSHA],requiredStartKiB=ready,
   availableKiB=mem(),capKiB=cap,floorKiB=floor,deadlineSec=limit,existingCompiler=leanPresent(),
   pinnedCoreActualSHA=coreActual,pinnedV31ActualSHA=v31,toolchain=ver,expected=sorted(want))),flush=True)
if os.environ.get('WIDER_GENERIC_RANK_WHEEL_V1_ALLOCATED')!='yes':raise SystemExit(0)
L=D/'generic-v1.local.log';J=D/'generic-v1.local.actual.json';O=D/'WiderRankWheelProductV1.olean'
assert not (L.exists() or J.exists() or O.exists())
begin=mem();assert begin>=ready and not leanPresent() and shutil.disk_usage(D).free>=4*2**30
args=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(T/'lean'),
      '--trust=0','--threads=1','-o',O.name,S.name]
t=time.monotonic();mn=begin;peak=0;stop=None
with L.open('xb') as f:
    q=subprocess.Popen(args,cwd=D,env=env,stdout=f,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,start_new_session=True)
    p=psutil.Process(q.pid)
    while q.poll() is None:
        r=0
        try:children=[p]+p.children(recursive=True)
        except psutil.Error:children=[]
        for c in children:
            try:r+=c.memory_info().rss//1024
            except psutil.Error:pass
        peak=max(peak,r);mn=min(mn,mem())
        if r>cap:stop='rss_cap'
        elif mn<floor:stop='available_floor'
        elif time.monotonic()-t>=limit:stop='deadline'
        if stop:
            try:os.killpg(q.pid,signal.SIGTERM)
            except ProcessLookupError:pass
            try:q.wait(timeout=2)
            except subprocess.TimeoutExpired:
                try:os.killpg(q.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                q.wait(timeout=5)
            break
        time.sleep(.15)
out=L.read_text(errors='replace')
hits=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",out,re.M)
aud={n:[k.strip() for k in v.split(',') if k.strip()] for n,v in hits}
diag=[x for x in out.splitlines() if re.search(r'\b(warning|error)(?:\([^\r\n)]*\))?:',x,re.I)]
o=[O.name,O.stat().st_size,sha(O)] if O.is_file() and not O.is_symlink() else None
ok=q.returncode==0 and stop is None and not diag and set(aud)==want and len(hits)==len(want) and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in aud.values()) and o is not None and sha(S)==srcSHA and sha(CB)==coreSHA
data=dict(scope='Generic Finset/Rat certificate only; no added Fibonacci cases or official stock credit.',
  source=[S.name,S.stat().st_size,srcSHA],toolchain=ver,parsedAudits=aud,expectedAudits=sorted(want),exit=q.returncode,guard=stop,
  diagnostics=diag,actualElapsedSec=round(time.monotonic()-t,4),actualPeakRSSKiB=peak,startAvailableKiB=begin,minAvailableKiB=mn,
  strictGenericLemmasVerified=ok,newFibonacciCases=0,officialStockVerified=False,resultingArtifacts=[o] if o else [],
  rawSHA256=sha(L),rawBytes=L.stat().st_size,pinnedCoreActualSHA=coreActual,pinnedV31ActualSHA=v31)
J.open('x').write(json.dumps(data,indent=2,sort_keys=True)+'\n')
print('ACTUAL',json.dumps(data,sort_keys=True))
print('ACTUAL_SHA256',sha(J))
print('RAW_TAIL',out[-3500:])
raise SystemExit(0 if ok else 1)
