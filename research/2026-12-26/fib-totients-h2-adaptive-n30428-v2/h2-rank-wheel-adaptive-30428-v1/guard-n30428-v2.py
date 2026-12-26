'''Isolated guarded strict Lean verification of Fibonacci totient comparison n30428.'''
from hashlib import sha256
from pathlib import Path
import json,os,psutil,re,shutil,signal,subprocess,time
D=Path(__file__).resolve().parent
B=D.parent
R=B.parents[1]
C=B/'h2-local-adaptive-core-v75'
M=B/'h2-rank-wheel-min-product-lean-v1'
F=R/'toolchain/formal-conjectures'
T=R/'toolchain/lean-4.33.1-linux/bin'
K=F/'.lake/packages'
S=D/'WiderRankWheel30428AdaptiveV2.lean'
CB=C/'WiderH2AdaptiveDevCore.olean'
A=C/'core.restored.local.actual.json'
srcSHA='10194addfa3c9490b9d519c8397242705e84dcb7cda6305baa607bc634570261'
coreSHA='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
coreActual='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
v34='61afe226c8ccdec8a45566a719eab4beb89ba31ab18fa3f9e7209e5eba3b0f42'
oldLedg='11af5eceb6136ab93948ddc1b8c91eb1956a26e7decf7bc6c57bfab2145a8110'
genericActual='8b4892669b2a2ab1bfe8dce005686ccadbe23b66cb37ac410858f586b500af65'
genericArtifact='adc7bd92987bbabf85136ed488431a8406e5d692a09a4d95a175dc2cb972fb01'
numericAudit='dbd3f86a4d23182824215347eaec05ea5c99aecda46f837acd58307fde86537e'
genSHA='47b7372017ed8d607a16b8fc045ae6f21aa609998c227086eccb3356ca24238a'
want={'WiderRankWheel30428AdaptiveV2.'+s for s in ('coprimeWheel','coverage','nodupXs','candidate_count','budget_exact','eulerTail','exactGap','comparison')}
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):
    assert p.is_file() and not p.is_symlink() and sha(p)==h,p.name
    return p

pin(S,srcSHA);pin(CB,coreSHA);pin(A,coreActual);pin(D/'prepare-n30428-v1-final.py',genSHA)
core=json.loads(A.read_bytes())
assert core['exit']==0 and core['trustedLocalOnly'] and core['reproducedPreviousArtifact'] and core['guard'] is None and not core['diagnostics']
assert core['resultingArtifacts'][0]==[CB.name,6028464,coreSHA]
pin(C/core['source'][0],core['source'][2]);pin(C/'core.restored.local.log',core['rawSHA256'])
ds=B/'h2-cached-segments-v79'
whole=json.loads(pin(ds/'WiderH2Segment17973-V34.local.actual.json',v34).read_bytes())
assert whole['range']==[17973,18484] and whole['exit']==0 and whole['strictOriginalWindowVerified'] and whole['guard'] is None and not whole['officialStockVerified']
assert whole['absorbedDisjointCases']==[18151] and whole['newUnique']==511 and whole['uniqueAfter']==13985
pin(ds/whole['source'][0],whole['source'][2]);pin(ds/whole['resultingArtifacts'][0][0],whole['resultingArtifacts'][0][2]);pin(ds/'WiderH2Segment17973-V34.local.log',whole['rawSHA256'])
ledger=json.loads(pin(B/'h2-verified-prefix-ledger-13984-with-18151.actual.json',oldLedg).read_bytes())
assert ledger['total']==13984 and ledger['range']==[4501,18484] and ledger['verifiedUniqueCases']==13985
assert [t['interval'] for t in ledger['disjointEvidence']]==[[29204,29204]] and [t['interval'] for t in ledger['absorbedDisjointEvidence']]==[[18151,18151]]
assert ledger['evidence'][-1]['originalActualSHA256']==v34
u=json.loads(pin(M/'generic-v1.local.actual.json',genericActual).read_bytes())
assert u['exit']==0 and u['strictGenericLemmasVerified'] and u['guard'] is None and not u['diagnostics'] and u['pinnedCoreActualSHA']==coreActual
assert u['resultingArtifacts']==[['WiderRankWheelProductV1.olean',132056,genericArtifact]]
pin(M/'WiderRankWheelProductV1.olean',genericArtifact);pin(M/u['source'][0],u['source'][2]);pin(M/'generic-v1.local.log',u['rawSHA256'])
num=json.loads(pin(D/'n30428-v1-final.independent.raw.json',numericAudit).read_bytes())
fix=json.loads(pin(D/'n30428-v2.static.json','221666c5cae12641d4ece27ee71dea23354e21d9fe007c70f84f257a9e6f0cb4').read_bytes())
assert fix['newSource']==[S.name,S.stat().st_size,srcSHA] and fix['oldSource']==num['source']
assert fix['independentArithmeticAuditSHA']==numericAudit
prior=json.loads(pin(D/'n30428-v1.local.actual.json',fix['previousDiagnosticSHA']).read_bytes())
assert prior['exit']==1 and prior['guard'] is None and not prior['strictNewOriginalComparisonVerified'] and prior['verifiedUniqueAfter']==13985
assert prior['source']==fix['oldSource'] and pin(D/prior['source'][0],prior['source'][2])
pin(D/'n30428-v1.local.log',prior['rawSHA256'])

assert (num['n'],num['rankAnchor'],num['numberRetained'],num['boundary'],num['budgetExponent'])==(30428,7607,877,44303167,21299)
assert (num['prefixChecked'],num['prefixNondivisors'],num['onlyDividesAmongChecked'],num['sliceCount'],num['maxRetainedPerSlice'])==(64,63,30427,146,12)
assert num['priorLedgerSHA']==oldLedg and num['priorDistinct']==13985
assert len(num['prefixRemainders'])==64 and sum(s[1]==0 for s in num['prefixRemainders'])==1
assert len(num['sliceDigests'])==146 and sum(s[3] for s in num['sliceDigests'])==877
lout=B/'h2-verified-prefix-ledger-13984-with-18151-and-30428.actual.json'
assert not lout.exists() and not lout.is_symlink()
def mem():return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def leanPresent():
    for p in psutil.process_iter(['name','memory_info']):
        try:
            name=p.info['name'] or ''
            mi=p.info['memory_info']
            if name.startswith(('lean','lake')) and mi and mi.rss>500000*1024:return True
        except psutil.Error:pass
    return False
paths=[D,M,C,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())]
env=dict(os.environ,PATH=str(T)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,paths)),
         GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
ver=subprocess.check_output([str(T/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert ver.startswith('Lean (version 4.33.1,') and '819816b2' in ver
cap,floor,ready,limit=4456448,1572864,6291456,180
print('PREFLIGHT',json.dumps(dict(source=[S.name,S.stat().st_size,srcSHA],requiredStartKiB=ready,
   availableKiB=mem(),capKiB=cap,floorKiB=floor,deadlineSec=limit,existingCompiler=leanPresent(),
   pinnedCoreActualSHA=coreActual,pinnedV34ActualSHA=v34,toolchain=ver,expected=sorted(want))),flush=True)
if os.environ.get('WIDER_EXACT30428_ADAPTIVE_V2_ALLOCATED')!='yes':raise SystemExit(0)
L=D/'n30428-v2.local.log';J=D/'n30428-v2.local.actual.json';O=D/'WiderRankWheel30428AdaptiveV2.olean'
assert not (L.exists() or J.exists() or O.exists())
begin=mem();assert begin>=ready and not leanPresent() and shutil.disk_usage(D).free>=4*2**30
args=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(T/'lean'),
      '--trust=0','--threads=1','-DwarningAsError=true','-o',O.name,S.name]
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

data=dict(scope='One exact original comparison at n30428, no official check or complete H2.',
  source=[S.name,S.stat().st_size,srcSHA],toolchain=ver,parsedAudits=aud,expectedAudits=sorted(want),exit=q.returncode,guard=stop,
  diagnostics=diag,actualElapsedSec=round(time.monotonic()-t,4),actualPeakRSSKiB=peak,startAvailableKiB=begin,minAvailableKiB=mn,
  strictNewOriginalComparisonVerified=ok,newFibonacciCases=int(ok),caseWindow=[30428,30428],verifiedUniqueAfter=13985+int(ok),
  pinnedGenericActualSHA=genericActual,numericAuditSHA=numericAudit,priorLedgerSHA=oldLedg,officialStockVerified=False,resultingArtifacts=[o] if o else [],
  rawSHA256=sha(L),rawBytes=L.stat().st_size,pinnedCoreActualSHA=coreActual,pinnedV34ActualSHA=v34,exactRepairManifestSHA='221666c5cae12641d4ece27ee71dea23354e21d9fe007c70f84f257a9e6f0cb4',previousDiagnosticSHA=fix['previousDiagnosticSHA'])
J.open('x').write(json.dumps(data,indent=2,sort_keys=True)+'\n')
jh=sha(J)
print('ACTUAL',json.dumps(data,sort_keys=True))
print('ACTUAL_SHA256',jh)
print('RAW_TAIL',out[-4200:])
if ok:
    ledger['disjointEvidence'].append(dict(interval=data['caseWindow'],source=str(S.relative_to(B)),sourceSHA256=srcSHA,compiledArtifact=o,actualSHA256=jh,
        independentArithmeticAuditSHA256=numericAudit,pinnedGenericActualSHA256=genericActual,publicAuditName='WiderRankWheel30428AdaptiveV2.comparison',
        verificationKind='strict local adaptive low candidate exact remainder exclusion'))
    ledger['priorLedgerSHA256']=oldLedg
    ledger['verifiedUniqueCases']=ledger['total']+len(ledger['disjointEvidence'])
    assert ledger['verifiedUniqueCases']==13986
    lout.open('x').write(json.dumps(ledger,sort_keys=True,indent=2)+'\n')
    print('LEDGER_SHA256',lout.name,lout.stat().st_size,sha(lout))
raise SystemExit(0 if ok else 1)
