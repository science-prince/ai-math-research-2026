'''Guard exactly one frozen 512-row V79 window. No Git or network writes.'''
from hashlib import sha256
from pathlib import Path
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent
D=P/'h2-cached-segments-v79'
R=P.parents[1]
F=R/'toolchain/formal-conjectures'
T=R/'toolchain/lean-4.33.1-linux/bin'
K=F/'.lake/packages'
C=P/'h2-local-adaptive-core-v75'
CORE='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
CB=C/'WiderH2AdaptiveDevCore.olean'
CS='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
CAT='f1eed047b9fcc4dd66dad522ab2e7478eaf06d804a2c92397d89118c34130d23'
AR='75387b96d56de11653de7a827b10260fd675a278ceb133f499eb61ae3c763ef4'
V32='0300082f800c43030e6b8ee9c0126c35078fa52d0e85afec2180e77b02d1fd64'
V32R=['785dcf0bd3514d393a6d4067788978072dc2cf52764a798ad963be4f6f5b2694',
      '2ed4b0d115a0d141c90eafbd1fac2ae6f153e06506077f8243340ba9ce5c5920',
      'a58688c7ebdd810ede772c7da10837bc1919ff6878018541c3d0ba38a945ff94']
HD={
18151:('h2-rank-wheel-min-product-lean-v1','n18151-v5','f7003970b9f6cc0cb36af929efb6c38b0d321f6d13080431845c7b567b39034a','strictNewOriginalComparisonVerified'),
29204:('h2-cached-segments-v79','hard-n29204-row-v18','77e052be0d1712bff55d14843b9c273ad2da7b819b83405a6b61a521cae527cd','strictTrustedFullOriginalRow'),
30428:('h2-rank-wheel-adaptive-30428-v1','n30428-v2','2780c37ed3822d47f40df6e510b38dd43f6234f071cfdbcf962f88adda556d5a','strictNewOriginalComparisonVerified'),
31310:('h2-rank-wheel-multi-31310-v1','n31310-multi-v2','dfc0c9702040893abbea850b209e2f920db3b206bc56fec907a081717fe9f91b','strictNewOriginalComparisonVerified')
}
allowed={'propext','Classical.choice','Quot.sound'}
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):
    assert p.is_file() and not p.is_symlink() and sha(p)==h,p
    return p
def j(p,h):return json.loads(pin(p,h).read_bytes())
def mem():return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def competing():
    for p in psutil.process_iter(['name','memory_info']):
        try:
            n=p.info['name'] or ''
            mi=p.info['memory_info']
            if n.startswith(('lean','lake')) and mi and mi.rss>500000*1024:return True
        except psutil.Error:pass
    return False
def physical(path,receipt):
    name,size,h=receipt
    p=pin(path/name,h)
    assert p.stat().st_size==size
    return p

def receipt(q):
    assert q['exit']==0 and q['guard'] is None and not q['diagnostics'] and not q['officialStockVerified']
    assert len(q['resultingArtifacts'])==1
def track(rec):
    assert rec['interval'][0]==rec['interval'][1]
    n=rec['interval'][0]
    ds,name,exact,flag=HD[n]
    sd=P/ds
    assert rec['actualSHA256']==exact
    q=j(sd/(name+'.local.actual.json'),exact)
    receipt(q)
    assert q[flag] and q['source'][2]==rec['sourceSHA256']
    assert q['resultingArtifacts']==[rec['compiledArtifact']]
    physical(sd,q['resultingArtifacts'][0])
    pin(sd/(name+'.local.log'),q['rawSHA256'])
    return n
a=argparse.ArgumentParser()
a.add_argument('action',choices=('preflight','verify'))
a.add_argument('--lo',type=int,required=True)
a.add_argument('--stage',type=int,required=True)
a.add_argument('--ledger-sha',required=True)
a.add_argument('--arithmetic-sha',required=True)
a.add_argument('--allocated',type=int)
args=a.parse_args()
lo=args.lo
assert lo==17461+(args.stage-33)*512 and 18997<=lo<=31504
assert all(re.fullmatch('[a-f0-9]{64}',z) for z in (args.ledger_sha,args.arithmetic_sha))
prefix=lo-4501
lfile=P/f'h2-verified-prefix-ledger-{prefix}-with-18151-and-30428-and-31310.actual.json'
ledger=j(lfile,args.ledger_sha)
assert ledger['range']==[4501,lo-1] and ledger['total']==prefix and ledger['registeredH2Total']==27004
assert ledger['verifiedUniqueCases']==prefix+len(ledger['disjointEvidence'])
k=4501
for q in ledger['evidence']:
    assert q['interval']==[k,k+q['count']-1]
    k+=q['count']
assert k==lo
extra=sorted(track(r) for r in ledger['disjointEvidence'])
abs_old=sorted(track(r) for r in ledger.get('absorbedDisjointEvidence',[]))
assert extra==[n for n in sorted(HD) if n>=lo] and abs_old==[n for n in sorted(HD) if n<lo]
last=ledger['evidence'][-1]
if lo==17461:
    assert args.ledger_sha==V32 and [q['originalActualSHA256'] for q in ledger['evidence'][-3:]]==V32R
    ds=P/'h2-cached-segment16949-v32-split'
    for i,(r,h) in enumerate(zip(ledger['evidence'][-3:],V32R),1):
        q=j(ds/f'part{i}.local.actual.json',h);receipt(q)
        assert q['strictOriginalSubwindowVerified'] and r['interval']==q['range']
        assert [r['compiledArtifact']]==q['resultingArtifacts']
        physical(ds,q['source']);physical(ds,r['compiledArtifact'])
        pin(ds/f'part{i}.local.log',q['rawSHA256'])
else:
    name=f'WiderH2Segment{lo-512}-V{args.stage-1}'
    q=j(D/(name+'.local.actual.json'),last['originalActualSHA256']);receipt(q)
    assert q['strictOriginalWindowVerified'] and q['range']==last['interval']
    previousOutside=set(q['explicitDisjointBefore'])-set(q['absorbedDisjointCases'])
    assert previousOutside<=set(extra) and len(previousOutside)==q['uniqueAfter']-prefix
    assert q['uniqueAfter']+len(set(extra)-previousOutside)==ledger['verifiedUniqueCases'] and q['source'][2]==last['sourceSHA256']
    assert q['resultingArtifacts']==[last['compiledArtifact']]
    physical(D,q['source']);physical(D,last['compiledArtifact']);pin(D/(name+'.local.log'),q['rawSHA256'])
cat=j(D/'MANIFEST.json',CAT)
assert len(cat['segments'])==47 and cat['range']==[7733,31504]
segment,=[z for z in cat['segments'] if z['range'][0]==lo]
source_name=segment['source'][0];hi=segment['range'][1]
assert source_name==f'WiderH2Segment{lo}.lean'
S=physical(D,segment['source'])
assert S.read_text().splitlines()[0]=='import WiderH2AdaptiveDevCore'
scopeAudit=segment['audit']
assert scopeAudit==S.stem+'.covered'
pin(P/'audit-restored-v79-next-inputs-v5.py',AR)
nf=P/f'audit-restored-v{args.stage}-v79-inputs-v5.raw.json'
arith=j(nf,args.arithmetic_sha)
assert arith['priorLedgerSHA256']==args.ledger_sha and arith['range']==segment['range'] and arith['cases']==hi-lo+1
assert arith['sourceSHA256']==segment['source'][2] and arith['routePayloadSHA256']==segment['routePayloadSHA256']
assert arith['words']==(hi-lo+32)//32 and arith['residualRows']==sum(segment['markerGroups'],[])
assert arith['residualCoprimeProbes']>=0 and re.fullmatch('[a-f0-9]{64}',arith['arithmeticRecordsSHA256'])
source=segment['source']
probes=arith['residualCoprimeProbes']
MIX=None
dr=P/'h2-rank-wheel-min-product-lean-v1'
if lo==17973:
    MIX='4ddff3c8ead5c0f4e43e15f351932fc07f29ef96dfec2c5d4c059ff56369bae3'
    nm=j(P/'v34-mixed.static.json',MIX)
    assert nm['range']==[17973,18484] and nm['originalSource']==source and nm['priorNumericalAuditSHA']==args.arithmetic_sha
    assert nm['singleton']==18151 and nm['knownActualSHA']==HD[18151][2] and nm['words']==16
    assert nm['oldRowOrder']==arith['residualRows'] and nm['unchangedRows']==[n for n in arith['residualRows'] if n!=18151]
    assert nm['routePayloadSHA']==arith['routePayloadSHA256'] and probes==nm['originalObservedProbes']==5028
    h=j(dr/'n18151-v5.local.actual.json',nm['knownActualSHA']);receipt(h)
    assert h['strictNewOriginalComparisonVerified'] and h['pinnedCoreActualSHA']==CORE and h['resultingArtifacts']==[nm['knownArtifact']]
    assert h['pinnedGenericActualSHA']==nm['knownGenericActualSHA']=='8b4892669b2a2ab1bfe8dce005686ccadbe23b66cb37ac410858f586b500af65'
    g=j(dr/'generic-v1.local.actual.json',nm['knownGenericActualSHA']);receipt(g)
    assert g['strictGenericLemmasVerified'] and g['pinnedCoreActualSHA']==CORE
    assert set(h['parsedAudits']['WiderRankWheel18151V5.comparison'])<=allowed and all(set(v)<=allowed for v in g['parsedAudits'].values())
    for rec,fname in ((g,'generic-v1'),(h,'n18151-v5')):
        physical(dr,rec['source']);physical(dr,rec['resultingArtifacts'][0]);pin(dr/(fname+'.local.log'),rec['rawSHA256'])
    source=nm['source'];S=physical(D,source);scopeAudit=nm['expectedAudit'];probes=nm['unchangedRowProbes']
    assert scopeAudit==S.stem+'.covered' and probes==4962
    assert S.read_text().splitlines()[:2]==['import WiderH2AdaptiveDevCore','import WiderRankWheel18151V5']
core=j(C/'core.restored.local.actual.json',CORE)
assert core['exit']==0 and core['trustedLocalOnly'] and core['reproducedPreviousArtifact'] and core['guard'] is None and not core['diagnostics']
assert core['resultingArtifacts']==[[CB.name,6028464,CS]]
physical(C,core['resultingArtifacts'][0]);physical(C,core['source'])
pin(C/'core.restored.local.log',core['rawSHA256'])
assert set(core['parsedAudits'])=={'WiderH2Route.block_sound','WiderH2VerifiedChunk.sound','WiderH2WindowProd.glue','WiderResidualBatch.allCertified'}
assert all(set(v)<=allowed for v in core['parsedAudits'].values())
cache_sha='da5da65436d98bab8890b456428563bb897365b0b3852f8a5cb06dacbe1988f6'
assert core['verifiedCacheActualSHA']==cache_sha
cache=j(P/'targeted-v75-cache-v1.actual.json',cache_sha)
assert cache['exit']==0 and cache['guard'] is None and cache['allNamedArtifactsPresent']
for n,size,h in cache['presentAfter']:
    f=K/'mathlib/.lake/build/lib/lean'/(n.replace('.','/')+'.olean')
    assert f.stat().st_size==size
    pin(f,h)
mf=j(F/'lake-manifest.json',cache['pinManifestSHA256'])
paths=[D,C,dr,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())]
env=dict(os.environ,PATH=str(T)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,paths)),GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
def head(x):
    return subprocess.check_output(['git','-C',str(x),'rev-parse','--verify','HEAD'],env=env,text=True,timeout=8).strip()
assert head(F)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert all(head(K/r['name'])==r['rev'] for r in mf['packages'])
ver=subprocess.check_output([str(T/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert ver.startswith('Lean (version 4.33.1,') and '819816b2' in ver
cap,floor,ready,limit=4456448,1572864,6291456,180
absorbed=[n for n in extra if n<=hi]
new=hi-lo+1-len(absorbed)
base=dict(scope='Strict local unchanged adjacent comparison window, no official H2 verdict.',stage=args.stage,source=source,range=segment['range'],
          priorCoverageLedgerSHA=args.ledger_sha,independentArithmeticAuditSHA=args.arithmetic_sha,expectedAudit=scopeAudit,
          probes=probes,originalCatalogSource=segment['source'],mixedSourceManifest=MIX,pinnedCoreActualSHA=CORE,toolchain=ver,
          explicitDisjointBefore=extra,alreadyAbsorbedBefore=abs_old,previousWindowReceiptSHA=last['originalActualSHA256'],
          capKiB=cap,floorKiB=floor,requiredStartKiB=ready,deadlineSec=limit)
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem(),existingCompiler=competing(),plannedNewUnique=new,disjointToAbsorb=absorbed),sort_keys=True),flush=True)
if args.action=='preflight':raise SystemExit(0)
assert args.allocated==lo
name=f'WiderH2Segment{lo}-V{args.stage}'
J=D/(name+'.local.actual.json')
G=D/(name+'.local.log')
O=D/(S.stem+'.olean')
assert not any(p.exists() or p.is_symlink() for p in (J,G,O))
lout=P/f'h2-verified-prefix-ledger-{hi-4500}-with-18151-and-30428-and-31310.actual.json'
assert not lout.exists() and not lout.is_symlink()
start=mem();assert start>=ready and not competing() and shutil.disk_usage(D).free>=4*2**30
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(T/'lean'),'--trust=0','--threads=1','-DwarningAsError=true','-o',O.name,S.name]
t=time.monotonic();low=start;peak=0;stop=None
with G.open('xb') as lg:
    q=subprocess.Popen(cmd,cwd=D,env=env,stdout=lg,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,start_new_session=True)
    p=psutil.Process(q.pid)
    while q.poll() is None:
        r=0
        try:children=[p]+p.children(recursive=True)
        except psutil.Error:children=[]
        for c in children:
            try:r+=c.memory_info().rss//1024
            except psutil.Error:pass
        peak=max(peak,r);low=min(low,mem())
        if r>cap:stop='rss_cap'
        elif low<floor:stop='available_floor'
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
        time.sleep(.2)
raw=G.read_text(errors='replace')
hs=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",raw,re.M)
ax={n:[a.strip() for a in v.split(',') if a.strip()] for n,v in hs}
diags=[x for x in raw.splitlines() if re.search(r'\b(warning|error)(?:\([^\r\n)]*\))?:',x,re.I)]
oa=[O.name,O.stat().st_size,sha(O)] if O.is_file() and not O.is_symlink() else None
ok=q.returncode==0 and stop is None and not diags and len(hs)==1 and set(ax)=={scopeAudit} and set(ax[scopeAudit])<=allowed and oa is not None and sha(S)==source[2] and sha(CB)==CS

out=dict(base,startAvailableKiB=start,minAvailableKiB=low,actualPeakRSSKiB=peak,actualElapsedSec=round(time.monotonic()-t,4),
         exit=q.returncode,guard=stop,diagnostics=diags,parsedAudits=ax,rawSHA256=sha(G),rawBytes=G.stat().st_size,
         strictOriginalWindowVerified=ok,verifiedContiguousEnd=hi if ok else lo-1,
         uniqueAfter=ledger['verifiedUniqueCases']+(new if ok else 0),newUnique=new if ok else 0,
         absorbedDisjointCases=absorbed if ok else [],officialStockVerified=False,resultingArtifacts=[oa] if oa else [])
J.open('x').write(json.dumps(out,indent=2,sort_keys=True)+'\n')
jh=sha(J)
print('ACTUAL',json.dumps(out,sort_keys=True))
print('ACTUAL_SHA256',jh)
print('RAW_TAIL',raw[-2500:])
if ok:
    ledger['evidence'].append(dict(interval=segment['range'],count=hi-lo+1,source=str(S.relative_to(P)),sourceSHA256=source[2],
                                   verificationKind='strict local unchanged original V79 window',originalActualSHA256=jh,logSHA256=out['rawSHA256'],
                                   compiledArtifact=oa,publicAuditName=scopeAudit,actualSeconds=out['actualElapsedSec'],
                                   independentArithmeticAuditSHA256=args.arithmetic_sha))
    for n in absorbed:
        entry,=[x for x in ledger['disjointEvidence'] if x['interval']==[n,n]]
        ledger['disjointEvidence'].remove(entry)
        ledger.setdefault('absorbedDisjointEvidence',[]).append(entry)
    ledger['priorLedgerSHA256']=args.ledger_sha
    ledger['range'][1]=hi
    ledger['total']=hi-4500
    ledger['verifiedUniqueCases']=out['uniqueAfter']
    assert ledger['verifiedUniqueCases']==ledger['total']+len(ledger['disjointEvidence'])
    assert ledger['total']==sum(x['count'] for x in ledger['evidence'])
    lout.open('x').write(json.dumps(ledger,indent=2,sort_keys=True)+'\n')
    print('LEDGER_SHA256',lout.name,lout.stat().st_size,sha(lout))
raise SystemExit(0 if ok else 1)
