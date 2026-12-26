"""One guarded check of exactly 512 original H2 cases; no official-stock claim."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent
D=P/'h2-cached-segments-v79'
C=P/'h2-local-adaptive-core-v75'
R=P.parents[1]
FC=R/'toolchain/formal-conjectures'
PK=FC/'.lake/packages'
TL=R/'toolchain/lean-4.33.1-linux/bin'
NS='WiderH2Segment14389ModularV27'
S=D/(NS+'.lean')
H='82655f10b3053c2ac02a7556094cb1737bab7323074eae32d7f223fe589b4ae7'
LV='19fdaefcd280e80cf989925f337b28d3bf9a28b1212a3a139e78d4096bec68d2'
EV='9e3823a7288880e30b1b003ed08d56b5c3c16f1ec1b8d5297a43f2544701b399'
GV='df0372147ede3ef493c5adebfc728d1828e0c6501523fda31d7f2bd128530dee'
V26='5d44e5b295187cf543537847b6926ed1682f807a349d7f44b109b0d696b6f49a'
A='362490c32d3579f075066412e739ad8106145a828afb6588a6cffbe5ddef3784'
SV='4930922cbacfea3b4b8837350167c817f5687bdc1956138fd16fc74d5ddeca9d'
BV='ce11b0f49851d3bf9566ad086448fcd93e14e9a195ac7e02ecdf956ec9fcf1c5'
coreHash='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
CB=C/'WiderH2AdaptiveDevCore.olean'
sha=lambda q:sha256(q.read_bytes()).hexdigest()
def pin(q,h):assert not q.is_symlink() and sha(q)==h,q.name
def js(q,h):pin(q,h);return json.loads(q.read_bytes())
parser=argparse.ArgumentParser()
parser.add_argument('phase',choices=('preflight','fourteenth'))
args=parser.parse_args()
pin(S,H);assert S.stat().st_size==13963 and S.read_text().splitlines()[0]=='import WiderHard14791V26'
p=P/'guard-hard-n14791-row-v26.py';pin(p,GV)
q=subprocess.run([os.sys.executable,str(p),'preflight'],check=True,capture_output=True,text=True,timeout=12)
assert q.stdout.startswith('PREFLIGHT ') and len(q.stdout.splitlines())==1
f=json.loads(q.stdout[10:])
assert f['referencePrefixLedgerSHA']==LV and f['caseIndex']==14791
a=js(D/'hard-n14791-row-v26.local.actual.json',V26)
assert a['strictTrustedFullOriginalRow'] and a['exit']==0 and a['guard'] is None and not a['diagnostics']
ALLOWED={'propext','Classical.choice','Quot.sound'}
assert a['source']==f['source'] and a['caseWindow']==[14791,14791] and a['originalStreams']=={'admissibleCells':4044,'rawCells':10540,'slices':84}
assert a['noncontiguousNewCases']==1 and a['verifiedUniqueCasesAfter']==9890 and not a['officialStockVerified']
assert len(a['parsedAudits'])==49 and set(a['parsedAudits'])==set(f['expectedAudits']) and all(set(v)<=ALLOWED for v in a['parsedAudits'].values())
pin(D/'hard-n14791-row-v26.local.log',a['rawSHA256'])
assert len(a['resultingArtifacts'])==1
va=a['resultingArtifacts'][0]
assert va==['WiderHard14791V26.olean',368760,'101698555fb54c897bb45b6d9a87e06806d05198a6f7f377857761d11aacf54f']
EB=D/va[0];assert EB.stat().st_size==va[1];pin(EB,va[2]);pin(CB,coreHash);assert CB.stat().st_size==6028464
l=js(P/'h2-verified-prefix-ledger-9888.actual.json',LV)
old=js(D/'thirteenth-v25-modular.local.actual.json',SV)
assert l['range']==[4501,14388] and l['total']==9888 and l['verifiedUniqueCases']==9889 and l['registeredH2Total']==27004
assert len(l['disjointEvidence'])==1 and l['disjointEvidence'][0]['interval']==[29204,29204]
assert l['disjointEvidence'][0]['actualSHA256']==a['disjointN29204ActualSHA']==f['disjointN29204ActualSHA']
cur=4501
for z in l['evidence']:
    assert z['interval']==[cur,cur+z['count']-1]
    cur+=z['count']
assert cur==14389 and l['evidence'][-1]['originalActualSHA256']==SV
assert old['strictTrustedExactNextContiguous'] and old['caseWindow']==[13877,14388] and old['exit']==0 and old['guard'] is None
pb,psz,pH=old['resultingArtifacts'][0]
assert pb=='WiderH2Segment13877ModularV25.olean' and (D/pb).stat().st_size==psz
pin(D/pb,pH);pin(D/'thirteenth-v25-modular.local.log',old['rawSHA256'])
plan=js(P/'fourteenth-v27-modular-packet-v1.static.json',EV)
raw=js(P/'audit-restored-fourteenth-v79-inputs-v2.raw.log',A)
known=D/'WiderH2Segment14389.lean';pin(known,BV)
assert plan['newSource']==[S.name,13963,H] and plan['originalCatalogSource']==[known.name,14732,BV]
assert plan['exactRowComparisonIndex']==14791 and plan['importedV26Source']==a['source'] and plan['importedV26ActualSHA']==V26
assert raw['sourceSHA256']==BV and raw['priorLedgerSHA256']==LV and raw['range']==[14389,14900] and raw['cases']==512 and raw['words']==16
assert raw['routePayloadSHA256']=='ca093d2731b7294cc9927c2e5390f611e1c19d146ba169a87a0348347398ce19'
assert raw['arithmeticRecordsSHA256']=='b20bb6f193b8a40d7ef4cd16a513a7347e2b98430a804dcaeb20184bb5d35a58'
assert raw['residualCoprimeProbes']==5619 and raw['residualRows']==[14390,14559,14564,14624,14791]
words=lambda x:re.findall(r'^private def word[0-9]+ : Nat := [0-9]+$',x.read_text(),re.M)
assert len(words(S))==16 and words(S)==words(known)
oldRows=lambda x:re.findall(r'⟨([0-9]+),[0-9]+,(?:true|false),',x.read_text())
assert [int(z) for z in oldRows(known)]==raw['residualRows']
assert [int(z) for z in oldRows(S)]==[z for z in raw['residualRows'] if z!=14791]
assert 'theorem covered : Claim 14389 14900' in S.read_text()
want={NS+'.covered'}
assert plan['expectedFinalAudit']==NS+'.covered'
libs=[D,C,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
env=dict(os.environ,PATH=str(TL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
mem=lambda:int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
cap,floor,ready,deadline=4456448,1572864,6291456,180
base={'scope':'512 contiguous original H2 cases; previously validated n14791 not double-counted.',
      'source':[S.name,13963,H],'caseWindow':[14389,14900],'arithmeticAuditSHA':A,'staticSubstitutionSHA':EV,
      'pinnedV26ActualSHA':V26,'pinnedV26Artifact':va,
      'pinnedCoreActualSHA':f['pinnedCoreActualSHA'],'pinnedCoreArtifact':[CB.name,6028464,coreHash],
      'priorPrefixLedgerSHA':LV,'priorContiguousH2Cases':9888,'priorUniqueH2CasesIncluding14791':9890,
      'toolchain':f['toolchain'],'capKiB':cap,'floorKiB':floor,'requiredStartKiB':ready,'deadlineSec':deadline,'expectedAudits':sorted(want)}
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem()),sort_keys=True),flush=True)
if args.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_V27_FOURTEENTH_MODULAR_ALLOCATED')=='yes'
bin=D/(NS+'.olean');log=D/'fourteenth-v27-modular.local.log';res=D/'fourteenth-v27-modular.local.actual.json'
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
  strictTrustedExactNextContiguous=g,newContiguousH2Cases=512 if g else 0,newUniqueH2Cases=511 if g else 0,verifiedContiguousAfter=10400 if g else 9888,verifiedUniqueAfter=10401 if g else 9890,officialStockVerified=False)
with res.open('x') as h:json.dump(z,h,indent=2,sort_keys=True);h.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(res),flush=True)
print('RAW_TAIL',raw[-4500:],flush=True)
raise SystemExit(0 if g else 1)
