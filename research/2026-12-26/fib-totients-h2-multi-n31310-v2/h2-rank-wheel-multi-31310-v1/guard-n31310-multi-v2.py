'''Isolated guarded strict Lean verification of Fibonacci totient comparison n31310.'''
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
S=D/'WiderRankWheel31310MultiV2.lean'
CB=C/'WiderH2AdaptiveDevCore.olean'
A=C/'core.restored.local.actual.json'
srcSHA='400c220e3ac1149d68c20184bef9865e8948b2dca388f7f43582331ca3154559'
coreSHA='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
coreActual='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
v35='d5915561ea85421feaa3820c1dadc524c03bf3b4b8ac91f63c94565348dc072e'
oldLedg='cf5a8748a28c930ecd76b76196b15373280da147636e8366567aaf189df27bc3'
genericActual='8b4892669b2a2ab1bfe8dce005686ccadbe23b66cb37ac410858f586b500af65'
genericArtifact='adc7bd92987bbabf85136ed488431a8406e5d692a09a4d95a175dc2cb972fb01'
numericAudit='daaa61b9af98676f179a053775c75d5de4067c196dee22bae4dfc2ae83a4d2e5'
genSHA='852b41508518f84841fa50e680fae9149e017597a068732dd16b1cd49c577e01'
want={'WiderRankWheel31310MultiV2.'+s for s in ('coprimeWheel','coverage','twoGroupsDisjoint','nodupXs','candidate_count','budget_exact','eulerTail','exactGap','comparison')}
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):
    assert p.is_file() and not p.is_symlink() and sha(p)==h,p.name
    return p

pin(S,srcSHA);pin(CB,coreSHA);pin(A,coreActual);pin(D/'prepare-n31310-multi-v1.py',genSHA)
core=json.loads(A.read_bytes())
assert core['exit']==0 and core['trustedLocalOnly'] and core['reproducedPreviousArtifact'] and core['guard'] is None and not core['diagnostics']
assert core['resultingArtifacts'][0]==[CB.name,6028464,coreSHA]
pin(C/core['source'][0],core['source'][2]);pin(C/'core.restored.local.log',core['rawSHA256'])
ds=B/'h2-cached-segments-v79'
whole=json.loads(pin(ds/'WiderH2Segment18485-V35.local.actual.json',v35).read_bytes())
assert whole['range']==[18485,18996] and whole['exit']==0 and whole['strictOriginalWindowVerified'] and whole['guard'] is None and not whole['officialStockVerified']
assert whole['absorbedDisjointCases']==[] and whole['newUnique']==512 and whole['uniqueAfter']==14498
pin(ds/whole['source'][0],whole['source'][2]);pin(ds/whole['resultingArtifacts'][0][0],whole['resultingArtifacts'][0][2]);pin(ds/'WiderH2Segment18485-V35.local.log',whole['rawSHA256'])
ledger=json.loads(pin(B/'h2-verified-prefix-ledger-14496-with-18151-and-30428.actual.json',oldLedg).read_bytes())
assert ledger['total']==14496 and ledger['range']==[4501,18996] and ledger['verifiedUniqueCases']==14498
assert [t['interval'] for t in ledger['disjointEvidence']]==[[29204,29204],[30428,30428]] and [t['interval'] for t in ledger['absorbedDisjointEvidence']]==[[18151,18151]]
assert ledger['evidence'][-1]['originalActualSHA256']==v35
u=json.loads(pin(M/'generic-v1.local.actual.json',genericActual).read_bytes())
assert u['exit']==0 and u['strictGenericLemmasVerified'] and u['guard'] is None and not u['diagnostics'] and u['pinnedCoreActualSHA']==coreActual
assert u['resultingArtifacts']==[['WiderRankWheelProductV1.olean',132056,genericArtifact]]
pin(M/'WiderRankWheelProductV1.olean',genericArtifact);pin(M/u['source'][0],u['source'][2]);pin(M/'generic-v1.local.log',u['rawSHA256'])
num=json.loads(pin(D/'n31310-multi-v1.independent.raw.json',numericAudit).read_bytes())
fix=json.loads(pin(D/'n31310-multi-v2.static.json','8fd5335a31d5621cd355f17710e8de850d0783df3345309f8297868ed4a0681a').read_bytes())
assert fix['newSource']==[S.name,S.stat().st_size,srcSHA] and fix['oldSource']==num['source']
assert fix['independentArithmeticAuditSHA']==numericAudit
prior=json.loads(pin(D/'n31310-multi-v1.local.actual.json',fix['previousDiagnosticSHA']).read_bytes())
assert prior['exit']==1 and prior['guard'] is None and not prior['strictNewOriginalComparisonVerified'] and prior['verifiedUniqueAfter']==14498
assert prior['source']==fix['oldSource'] and pin(D/prior['source'][0],prior['source'][2])
pin(D/'n31310-multi-v1.local.log',prior['rawSHA256'])

assert (num['n'],num['rankMinima'],num['distinctRetained'],num['boundary'],num['budgetExponent'])==(31310,[31,101],1372,180667,21917)
assert (num['prefixNondivisors'],num['oldResidualGcdProbes'],num['duplicateCount'],num['sliceCount'])==(8,590,23,192)
assert num['priorLedgerSHA']==oldLedg and num['priorDistinct']==14498
assert len(num['prefixRemainders'])==8 and all(s[1]>0 for s in num['prefixRemainders'])
assert len(num['perSlice'])==192 and sum(s[3] for s in num['perSlice'])==1372
lout=B/'h2-verified-prefix-ledger-14496-with-18151-and-30428-and-31310.actual.json'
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
   pinnedCoreActualSHA=coreActual,pinnedV35ActualSHA=v35,toolchain=ver,expected=sorted(want))),flush=True)
if os.environ.get('WIDER_EXACT31310_MULTI_V2_ALLOCATED')!='yes':raise SystemExit(0)
L=D/'n31310-multi-v2.local.log';J=D/'n31310-multi-v2.local.actual.json';O=D/'WiderRankWheel31310MultiV2.olean'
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

data=dict(scope='One exact original comparison at n31310, no official check or complete H2.',
  source=[S.name,S.stat().st_size,srcSHA],toolchain=ver,parsedAudits=aud,expectedAudits=sorted(want),exit=q.returncode,guard=stop,
  diagnostics=diag,actualElapsedSec=round(time.monotonic()-t,4),actualPeakRSSKiB=peak,startAvailableKiB=begin,minAvailableKiB=mn,
  strictNewOriginalComparisonVerified=ok,newFibonacciCases=int(ok),caseWindow=[31310,31310],verifiedUniqueAfter=14498+int(ok),
  pinnedGenericActualSHA=genericActual,numericAuditSHA=numericAudit,priorLedgerSHA=oldLedg,officialStockVerified=False,resultingArtifacts=[o] if o else [],
  rawSHA256=sha(L),rawBytes=L.stat().st_size,pinnedCoreActualSHA=coreActual,pinnedV35ActualSHA=v35,exactRepairManifestSHA='8fd5335a31d5621cd355f17710e8de850d0783df3345309f8297868ed4a0681a',previousDiagnosticSHA=fix['previousDiagnosticSHA'])
J.open('x').write(json.dumps(data,indent=2,sort_keys=True)+'\n')
jh=sha(J)
print('ACTUAL',json.dumps(data,sort_keys=True))
print('ACTUAL_SHA256',jh)
print('RAW_TAIL',out[-4200:])
if ok:
    ledger['disjointEvidence'].append(dict(interval=data['caseWindow'],source=str(S.relative_to(B)),sourceSHA256=srcSHA,compiledArtifact=o,actualSHA256=jh,
        independentArithmeticAuditSHA256=numericAudit,pinnedGenericActualSHA256=genericActual,publicAuditName='WiderRankWheel31310MultiV2.comparison',
        verificationKind='strict local first-fit four-AP exact remainder exclusion'))
    ledger['priorLedgerSHA256']=oldLedg
    ledger['verifiedUniqueCases']=ledger['total']+len(ledger['disjointEvidence'])
    assert ledger['verifiedUniqueCases']==14499
    lout.open('x').write(json.dumps(ledger,sort_keys=True,indent=2)+'\n')
    print('LEDGER_SHA256',lout.name,lout.stat().st_size,sha(lout))
raise SystemExit(0 if ok else 1)
