"""One exact resumed 512-case window; imported disjoint row is counted only once."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
R=P.parents[1];FC=R/'toolchain/formal-conjectures';PK=FC/'.lake/packages';TL=R/'toolchain/lean-4.33.1-linux/bin'




NS='WiderH2Segment11317ModularV23';S=D/(NS+'.lean')
H='9dfdb810057981368dec826a99ef80b82e763bba4bc292b8af98f53d19557888'
LV='db4dd49ac3b7c5ea31ea51f1bbcb8ac58d0571bfbc5a6a6a73757710d470707e'
EV='8aadff6315ab94409c6e5acc3aeec18047a0cd1523a2ff2f3377df39e7999fe4'
GV='098e4829d91f9acf54bce0d916d9ce31304c91c466d9a704afe2cbbf4d83d5a8'
V21='f9d2dff1b134a46e0a18f0ae84e58eda1a774ed0dcc9697516f3e2e4b0cbf60b'
A='49169f1729c1e43a8313a86d597deaf27429154e81256e9855f3aa72061d4c6d'
SV='4bfa9c205ea92b1cd57a1d845c22e90f5ac7b2628b4c179957345e10aa9f1a2e'
BV='2dbe18cde1b1f4ab272228cc91c8529e452a417890a7298bf0600c5a4339d0cb'
coreHash='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
CB=C/'WiderH2AdaptiveDevCore.olean'
sha=lambda q:sha256(q.read_bytes()).hexdigest()
def pin(q,h):assert not q.is_symlink() and sha(q)==h,q.name
def js(q,h):pin(q,h);return json.loads(q.read_bytes())
parser=argparse.ArgumentParser();parser.add_argument('phase',choices=('preflight','eighth'));parser.add_argument('--v22-actual-sha',required=True);args=parser.parse_args()
V22=args.v22_actual_sha;assert re.fullmatch('[a-f0-9]{64}',V22)
pin(S,H);assert S.stat().st_size==18090 and S.read_text().splitlines()[0]=='import WiderHardWheel11570V22'
p=P/'guard-hard-n11570-row-v22.py';pin(p,GV)
q=subprocess.run([os.sys.executable,str(p),'preflight','--v21-actual-sha',V21],check=True,capture_output=True,text=True,timeout=12)
assert q.stdout.startswith('PREFLIGHT ') and len(q.stdout.splitlines())==1
f=json.loads(q.stdout[10:]);assert f['referencePrefixLedgerSHA']==LV and f['caseIndex']==11570
a=js(D/'hard-n11570-row-v22.local.actual.json',V22)
assert a['strictTrustedExactFullOriginalRow'] and a['exit']==0 and a['guard'] is None and not a['diagnostics']
ALLOWED={'propext','Classical.choice','Quot.sound'}
assert a['source']==f['source'] and a['caseIndex']==11570 and a['wheelTerms']==4838 and a['uniqueSlices']==80 and a['newDisjointH2Cases']==1
assert set(a['parsedAudits'])==set(f['expectedAudits']) and all(set(v)<=ALLOWED for v in a['parsedAudits'].values())
assert not a['officialStockVerified']
pin(D/'hard-n11570-row-v22.local.log',a['rawSHA256'])
assert len(a['resultingArtifacts'])==1
va=a['resultingArtifacts'][0];assert va[0]=='WiderHardWheel11570V22.olean';EB=D/va[0]
assert EB.stat().st_size==va[1];pin(EB,va[2]);pin(CB,coreHash);assert CB.stat().st_size==6028464
l=js(P/'h2-verified-prefix-ledger-6816.actual.json',LV)
old=js(D/'seventh-restored.local.actual.json',SV)
assert l['range']==[4501,11316] and l['total']==6816 and l['verifiedUniqueCases']==6817 and l['registeredH2Total']==27004
assert l['disjointEvidence'][0]['interval']==[29204,29204]
cur=4501
for z in l['evidence']:
    assert z['interval']==[cur,cur+z['count']-1];cur+=z['count']
assert cur==11317 and l['evidence'][-1]['originalActualSHA256']==SV
assert old['trustedLocalOnly'] and old['caseWindow']==[10805,11316] and old['exit']==0 and old['guard'] is None
pb,psz,pH=old['resultingArtifacts'][0];assert pb=='WiderH2Segment10805.olean' and (D/pb).stat().st_size==psz;pin(D/pb,pH)
pin(D/'seventh-restored.local.log',old['rawSHA256'])
plan=js(P/'eighth-v23-modular-packet-v1.static.json',EV);raw=js(P/'audit-restored-eighth-v79-inputs-v2.raw.log',A)
known=D/'WiderH2Segment11317.lean';pin(known,BV)
assert plan['newSource']==[S.name,18090,H] and plan['originalCatalogSource']==[known.name,known.stat().st_size,BV]
assert plan['exactRowComparisonIndex']==11570 and plan['importedV22Source']==a['source']
assert raw['sourceSHA256']==BV and raw['priorLedgerSHA256']==LV and raw['range']==[11317,11828] and raw['cases']==512 and raw['words']==16
assert raw['routePayloadSHA256']=='225f00249c03c2327b5aeb995b09e524ad13277a93db6f17bdeb18af4777463f'
assert raw['arithmeticRecordsSHA256']=='b65d92dc8b21271ec489ab2ac31410f782dd8ec1622030b0ca345403656b285d'
assert raw['residualCoprimeProbes']==9840 and raw['residualRows']==[11324,11345,11384,11431,11491,11525,11570,11689,11744,11765,11767,11815]
words=lambda x:re.findall(r'^private def word[0-9]+ : Nat := [0-9]+$',x.read_text(),re.M)
assert len(words(S))==16 and words(S)==words(known)
oldRows=lambda x:re.findall(r'⟨([0-9]+),[0-9]+,(?:true|false),',x.read_text())
assert [int(z) for z in oldRows(known)]==raw['residualRows']
assert [int(z) for z in oldRows(S)]==[z for z in raw['residualRows'] if z!=11570]
assert 'theorem covered : Claim 11317 11828' in S.read_text()
want={NS+'.covered'};assert plan['expectedFinalAudit']==NS+'.covered'
libs=[D,C,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
env=dict(os.environ,PATH=str(TL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
mem=lambda:int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
cap,floor,ready,deadline=4456448,1572864,6291456,180
base={'scope':'512 contiguous original H2 cases; one previously validated disjoint comparison n11570 imported and not double-counted.',
      'source':[S.name,18090,H],'caseWindow':[11317,11828],'arithmeticAuditSHA':A,'staticSubstitutionSHA':EV,
      'pinnedV22ActualSHA':V22,'pinnedV22Artifact':va,
      'pinnedCoreActualSHA':f['pinnedCoreActualSHA'],'pinnedCoreArtifact':[CB.name,6028464,coreHash],
      'priorPrefixLedgerSHA':LV,'priorContiguousH2Cases':6816,'priorUniqueH2CasesIncluding11570':6818,
      'toolchain':f['toolchain'],'capKiB':cap,'floorKiB':floor,'requiredStartKiB':ready,'deadlineSec':deadline,'expectedAudits':sorted(want)}
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem()),sort_keys=True),flush=True)
if args.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_V23_EIGHTH_MODULAR_ALLOCATED')=='yes'
bin=D/(NS+'.olean');log=D/'eighth-v23-modular.local.log';res=D/'eighth-v23-modular.local.actual.json'
assert not any(D.glob(NS+'.olean*')) and not log.exists() and not res.exists()
first=mem();assert first>=ready and shutil.disk_usage(D).free>=4*2**30
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(TL/'lean'),'--trust=0','--threads=1','-o',bin.name,S.name]
t=time.monotonic();low=first;peak=0;stop=None;observed={}
regex=r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$"
def seeing(p,rss):
    s=time.monotonic()-t
    for n,_ in re.findall(regex,p.read_text(errors='replace'),re.M):
        if n not in observed:
            observed[n]=[round(s,3),rss]
            print('GATE',n,*observed[n],flush=True)
with log.open('xb') as out:
    q=subprocess.Popen(cmd,cwd=D,env=env,stdout=out,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,start_new_session=True)
    x=psutil.Process(q.pid)
    while q.poll() is None:
        try:ps=[x,*x.children(recursive=True)]
        except psutil.Error:ps=[]
        rss=0
        for u in ps:
            try:rss+=u.memory_info().rss//1024
            except psutil.Error:pass
        low=min(low,mem());peak=max(peak,rss)
        seeing(log,rss)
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
seeing(log,None)
raw=log.read_text(errors='replace');hits=re.findall(regex,raw,re.M)
au={k:[v.strip() for v in a.split(',') if v.strip()] for k,a in hits}
di=[l for l in raw.splitlines() if re.search(r'\b(warning|error)(?:\([^\r\n)]*\))?:',l,re.I)]
b=[bin.name,bin.stat().st_size,sha(bin)] if bin.is_file() and not bin.is_symlink() else None

g=q.returncode==0 and stop is None and not di and set(au)==want and len(hits)==len(want) and all(set(a)<=ALLOWED for a in au.values()) and b is not None and sha(S)==H and sha(CB)==coreHash and sha(EB)==va[2]
z=dict(base,actualElapsedSec=round(time.monotonic()-t,3),actualPeakRSSKiB=peak,minAvailableKiB=low,startAvailableKiB=first,
  guard=stop,exit=q.returncode,diagnostics=di,parsedAudits=au,axMarkerFirstObservedSecAndRSSKiB=observed,
  resultingArtifacts=[b] if b else [],rawBytes=log.stat().st_size,rawSHA256=sha(log),
  strictTrustedExactNextContiguous=g,newContiguousH2Cases=512 if g else 0,newUniqueH2Cases=511 if g else 0,verifiedContiguousAfter=7328 if g else 6816,verifiedUniqueAfter=7329 if g else 6818,officialStockVerified=False)
with res.open('x') as h:json.dump(z,h,indent=2,sort_keys=True);h.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(res),flush=True)
print('RAW_TAIL',raw[-4500:],flush=True)
raise SystemExit(0 if g else 1)
