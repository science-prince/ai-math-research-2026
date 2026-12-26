"""One exact strict Lean test of the original n18151 comparison using the verified product theorem."""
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
S=D/'WiderRankWheel18151V5.lean'
CB=C/'WiderH2AdaptiveDevCore.olean'
A=C/'core.restored.local.actual.json'
srcSHA='5e1503cec93575929b9ea8f3d752db390984e6f3050728b9b8749112d4fe88c4'
coreSHA='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
coreActual='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
v31='302b2e24fae56beade844cd0f11f9a713f1bacb13f92a2315d925f683494b4d3'
changedStatic='380c63f6a3d7dfe1e14faf3211b645e44eeb094cd6dc4046c32d881443acc6fa'
previousStop='46f3919e9399308cbd776a1cbed7e631d0e7cd2a1a08035e6913ef25bcfb639b'
genericActual='8b4892669b2a2ab1bfe8dce005686ccadbe23b66cb37ac410858f586b500af65'
genericArtifact='adc7bd92987bbabf85136ed488431a8406e5d692a09a4d95a175dc2cb972fb01'
numericAudit='1c31e4ee9567b966e73ef66ec785a596fae7b3658c35e58608b3731a09d00de9'
want={'WiderRankWheel18151V5.'+s for s in ('coverage','nodupXs','candidate_count','budget_exact','eulerTail','exactGap','comparison')}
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
uv=json.loads(pin(D/'generic-v1.local.actual.json',genericActual).read_bytes())
assert uv['exit']==0 and uv['strictGenericLemmasVerified'] and uv['guard'] is None and not uv['diagnostics']
assert uv['resultingArtifacts']==[['WiderRankWheelProductV1.olean',132056,genericArtifact]]
pin(D/'WiderRankWheelProductV1.olean',genericArtifact)
assert sha(D/'generic-v1.local.log')==uv['rawSHA256']
num=json.loads(pin(D/'n18151-v1-independent.raw.json',numericAudit).read_bytes())
assert (num['n'],num['candidateCount'],num['boundary'],num['budgetExponent'])==(18151,622,3671243,12706)
assert num['priorLedgerSHA']=='64dd9696d74e9bcc130a3c33004619e699ac444eea09be62eb8519695c5c4e7d'
assert num['projectedUniqueIfLeanPasses']==12450
st=json.loads(pin(D/'n18151-v3.static.json',changedStatic).read_bytes())
assert st['source']==['WiderRankWheel18151V3.lean',27251,'535c2f37c9dea29b1c90905ebd494384c810641ab3daa3d6005381bf84d01f18'] and st['auditedSlices']==36 and st['maxTermsPerSlice']==19
prior=json.loads(pin(D/'n18151-v1.local.actual.json',previousStop).read_bytes())
assert prior['exit']==-15 and prior['guard']=='rss_cap' and not prior['strictNewOriginalComparisonVerified'] and not prior['parsedAudits']
diagActual='b5de32f3290906c5864511f3d4f87277379a144b46c9ba3a6508e92a5122775b'
prev=json.loads(pin(D/'n18151-v3.local.actual.json',diagActual).read_bytes())
assert prev['exit']==1 and prev['guard'] is None and prev['diagnostics'] and not prev['strictNewOriginalComparisonVerified']
assert set(prev['parsedAudits']['WiderRankWheel18151V3.coverage'])=={'propext','Classical.choice','Quot.sound'}
assert set(prev['parsedAudits']['WiderRankWheel18151V3.nodupXs'])=={'propext','Classical.choice','Quot.sound'}
previousV4SHA='32b438176dfde2880b1c3ce47f2cbae4d4108c10b3cda289197777ad8fa59d7b'
previousV4=json.loads(pin(D/'n18151-v4.local.actual.json',previousV4SHA).read_bytes())
assert previousV4['exit']==1 and previousV4['guard'] is None and len(previousV4['diagnostics'])==2
assert not previousV4['strictNewOriginalComparisonVerified'] and previousV4['verifiedUniqueAfter']==12449
assert S.stat().st_size==28426
def mem():return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def leanPresent():
    for p in psutil.process_iter(['name','memory_info']):
        try:
            name=p.info['name'] or ''
            mi=p.info['memory_info']
            if name.startswith(('lean','lake')) and mi and mi.rss>500000*1024:return True
        except psutil.Error:pass
    return False
paths=[D,C,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())]
env=dict(os.environ,PATH=str(T)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,paths)),
         GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
ver=subprocess.check_output([str(T/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert ver.startswith('Lean (version 4.33.1,') and '819816b2' in ver
cap,floor,ready,limit=4456448,1572864,6291456,90
print('PREFLIGHT',json.dumps(dict(source=[S.name,S.stat().st_size,srcSHA],requiredStartKiB=ready,
   availableKiB=mem(),capKiB=cap,floorKiB=floor,deadlineSec=limit,existingCompiler=leanPresent(),
   pinnedCoreActualSHA=coreActual,pinnedV31ActualSHA=v31,toolchain=ver,expected=sorted(want))),flush=True)
if os.environ.get('WIDER_EXACT18151_RANK_WHEEL_V5_ALLOCATED')!='yes':raise SystemExit(0)
L=D/'n18151-v5.local.log';J=D/'n18151-v5.local.actual.json';O=D/'WiderRankWheel18151V5.olean'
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
data=dict(scope='One exact original comparison at n18151; not an official stock check or complete H2.',
  source=[S.name,S.stat().st_size,srcSHA],toolchain=ver,parsedAudits=aud,expectedAudits=sorted(want),exit=q.returncode,guard=stop,
  diagnostics=diag,actualElapsedSec=round(time.monotonic()-t,4),actualPeakRSSKiB=peak,startAvailableKiB=begin,minAvailableKiB=mn,
  strictNewOriginalComparisonVerified=ok,newFibonacciCases=int(ok),verifiedUniqueAfter=12449+int(ok),pinnedGenericActualSHA=genericActual,numericAuditSHA=numericAudit,changedBlocksProofInputsSHA=changedStatic,previousResourceStopSHA=previousStop,previousDiagnosticActualSHA=diagActual,previousV4ActualSHA=previousV4SHA,officialStockVerified=False,resultingArtifacts=[o] if o else [],
  rawSHA256=sha(L),rawBytes=L.stat().st_size,pinnedCoreActualSHA=coreActual,pinnedV31ActualSHA=v31)
J.open('x').write(json.dumps(data,indent=2,sort_keys=True)+'\n')
print('ACTUAL',json.dumps(data,sort_keys=True))
print('ACTUAL_SHA256',sha(J))
print('RAW_TAIL',out[-3500:])
raise SystemExit(0 if ok else 1)
