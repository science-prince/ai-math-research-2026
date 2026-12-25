"""One exact next 512-case window; n14209 is included but not counted a second time."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
R=P.parents[1];FC=R/'toolchain/formal-conjectures';PK=FC/'.lake/packages';TL=R/'toolchain/lean-4.33.1-linux/bin'




NS='WiderH2Segment13877ModularV25';S=D/(NS+'.lean')
H='b9fcb6c18fa86ced2a19552e75541d4462da2e1e1503fb6cbe756bd202b68b95'
LV='a463ce57e74d7001eb0d46b0e876ffa799cfcc8657218027933ef2db40b375e8'
EV='1548a78f47eef6b0d243b064acbf7da4bf38e454dbca68719d2d6e8004a4b671'
GV='c7a853f8c91f2bdf28ef2d372cd64b09fac66f833ee670212a206ca0d77c5c32'
V24='bce990ff667548b873ad0dd1748e7a953db5aff4faa9846adc4c1b805f7c7cc1'
A='d21724c876eea54fb32f0c692568f60766db168724f73a7e466e410ab938f8a1'
SV='10a5329373dfe8432e275d2bac6f811d2786645b346a7c485085083a29f93922'
BV='068bcf31cf14faecf8f431ac2609ff027527ea834a731c75c1b70f1b05f2f317'
coreHash='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
CB=C/'WiderH2AdaptiveDevCore.olean'
sha=lambda q:sha256(q.read_bytes()).hexdigest()
def pin(q,h):assert not q.is_symlink() and sha(q)==h,q.name
def js(q,h):pin(q,h);return json.loads(q.read_bytes())
parser=argparse.ArgumentParser();parser.add_argument('phase',choices=('preflight','thirteenth'));args=parser.parse_args()
pin(S,H);assert S.stat().st_size==13850 and S.read_text().splitlines()[0]=='import WiderHard14209V24'
p=P/'guard-hard-n14209-row-v24.py';pin(p,GV)
q=subprocess.run([os.sys.executable,str(p),'preflight'],check=True,capture_output=True,text=True,timeout=12)
assert q.stdout.startswith('PREFLIGHT ') and len(q.stdout.splitlines())==1
f=json.loads(q.stdout[10:]);assert f['referencePrefixLedgerSHA']==LV and f['caseIndex']==14209
a=js(D/'hard-n14209-row-v24.local.actual.json',V24)
assert a['strictTrustedFullOriginalRow'] and a['exit']==0 and a['guard'] is None and not a['diagnostics']
ALLOWED={'propext','Classical.choice','Quot.sound'}
assert a['source']==f['source'] and a['caseWindow']==[14209,14209] and a['originalStreams']=={'admissibleCells':3984,'rawCells':8670,'slices':70}
assert a['noncontiguousNewCases']==1 and a['verifiedUniqueCasesAfter']==9378 and not a['officialStockVerified']
assert set(a['parsedAudits'])==set(f['expectedAudits']) and all(set(v)<=ALLOWED for v in a['parsedAudits'].values())
pin(D/'hard-n14209-row-v24.local.log',a['rawSHA256'])
assert len(a['resultingArtifacts'])==1
va=a['resultingArtifacts'][0];assert va==['WiderHard14209V24.olean',418680,'115305b738d3f3e81f8ef8584e82f80850fc34c3afe80608c566137e8933150e']
EB=D/va[0];assert EB.stat().st_size==va[1];pin(EB,va[2]);pin(CB,coreHash);assert CB.stat().st_size==6028464
l=js(P/'h2-verified-prefix-ledger-9376.actual.json',LV)
old=js(D/'twelfth-restored.local.actual.json',SV)
assert l['range']==[4501,13876] and l['total']==9376 and l['verifiedUniqueCases']==9377 and l['registeredH2Total']==27004
assert len(l['disjointEvidence'])==1 and l['disjointEvidence'][0]['interval']==[29204,29204]
assert l['disjointEvidence'][0]['actualSHA256']==a['disjointN29204ActualSHA']==f['disjointN29204ActualSHA']
cur=4501
for z in l['evidence']:
    assert z['interval']==[cur,cur+z['count']-1];cur+=z['count']
assert cur==13877 and l['evidence'][-1]['originalActualSHA256']==SV
assert old['trustedLocalOnly'] and old['caseWindow']==[13365,13876] and old['exit']==0 and old['guard'] is None
pb,psz,pH=old['resultingArtifacts'][0];assert pb=='WiderH2Segment13365.olean' and (D/pb).stat().st_size==psz;pin(D/pb,pH)
pin(D/'twelfth-restored.local.log',old['rawSHA256'])
plan=js(P/'thirteenth-v25-modular-packet-v1.static.json',EV);raw=js(P/'audit-restored-thirteenth-v79-inputs-v2.raw.log',A)
known=D/'WiderH2Segment13877.lean';pin(known,BV)
assert plan['newSource']==[S.name,13850,H] and plan['originalCatalogSource']==[known.name,14657,BV]
assert plan['exactRowComparisonIndex']==14209 and plan['importedV24Source']==a['source'] and plan['importedV24ActualSHA']==V24
assert raw['sourceSHA256']==BV and raw['priorLedgerSHA256']==LV and raw['range']==[13877,14388] and raw['cases']==512 and raw['words']==16
assert raw['routePayloadSHA256']=='e2e0edaf25a00dce19a04e0ce50b0375e29bec2a28506026716d046d2205a748'
assert raw['arithmeticRecordsSHA256']=='f32a2d496f2cccdb4b3d4a6183072c3ea5f595f4cf5a0450d121a10fe1c6788a'
assert raw['residualCoprimeProbes']==5155 and raw['residualRows']==[14084,14090,14209,14335]
words=lambda x:re.findall(r'^private def word[0-9]+ : Nat := [0-9]+$',x.read_text(),re.M)
assert len(words(S))==16 and words(S)==words(known)
oldRows=lambda x:re.findall(r'⟨([0-9]+),[0-9]+,(?:true|false),',x.read_text())
assert [int(z) for z in oldRows(known)]==raw['residualRows']
assert [int(z) for z in oldRows(S)]==[z for z in raw['residualRows'] if z!=14209]
assert 'theorem covered : Claim 13877 14388' in S.read_text()
want={NS+'.covered'};assert plan['expectedFinalAudit']==NS+'.covered'
libs=[D,C,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
env=dict(os.environ,PATH=str(TL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
mem=lambda:int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
cap,floor,ready,deadline=4456448,1572864,6291456,180
base={'scope':'512 contiguous original H2 cases; one previously validated disjoint comparison n14209 imported and not double-counted.',
      'source':[S.name,13850,H],'caseWindow':[13877,14388],'arithmeticAuditSHA':A,'staticSubstitutionSHA':EV,
      'pinnedV24ActualSHA':V24,'pinnedV24Artifact':va,
      'pinnedCoreActualSHA':f['pinnedCoreActualSHA'],'pinnedCoreArtifact':[CB.name,6028464,coreHash],
      'priorPrefixLedgerSHA':LV,'priorContiguousH2Cases':9376,'priorUniqueH2CasesIncluding14209':9378,
      'toolchain':f['toolchain'],'capKiB':cap,'floorKiB':floor,'requiredStartKiB':ready,'deadlineSec':deadline,'expectedAudits':sorted(want)}
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem()),sort_keys=True),flush=True)
if args.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_V25_THIRTEENTH_MODULAR_ALLOCATED')=='yes'
bin=D/(NS+'.olean');log=D/'thirteenth-v25-modular.local.log';res=D/'thirteenth-v25-modular.local.actual.json'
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
  strictTrustedExactNextContiguous=g,newContiguousH2Cases=512 if g else 0,newUniqueH2Cases=511 if g else 0,verifiedContiguousAfter=9888 if g else 9376,verifiedUniqueAfter=9889 if g else 9378,officialStockVerified=False)
with res.open('x') as h:json.dump(z,h,indent=2,sort_keys=True);h.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(res),flush=True)
print('RAW_TAIL',raw[-4500:],flush=True)
raise SystemExit(0 if g else 1)
