"""One strict exact original n11570 comparison, after known clean pinned V21."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
R=P.parents[1];FC=R/'toolchain/formal-conjectures';PK=FC/'.lake/packages';TL=R/'toolchain/lean-4.33.1-linux/bin'



NS='WiderHardWheel11570V22';S=D/(NS+'.lean')
H='03ef19c30c9da882c9a91fce6dfd540bf7b7f1e9473ff4d8a6b76ecffd0acbd6'
P21='e97f5680c57cf86e3a1d58f40a1751f268a4af23cffec1d7a11f35d8202cc5a4'
W='a0fae482a2a98332029bd7313effcd10d15d69b0ebf4f4104a5c6612a269ce40'
NA='296e4c552859a6b86f3ad77b730936a06c04b8b3f3bf54800eb7c3f59f7e6241'
PL='db4dd49ac3b7c5ea31ea51f1bbcb8ac58d0571bfbc5a6a6a73757710d470707e'
CQ='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
coreHash='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
CB=C/'WiderH2AdaptiveDevCore.olean'
sha=lambda q:sha256(q.read_bytes()).hexdigest()
def pin(q,h):assert not q.is_symlink() and sha(q)==h,q.name
def js(q,h):pin(q,h);return json.loads(q.read_bytes())
parser=argparse.ArgumentParser();parser.add_argument('phase',choices=('preflight','row'));parser.add_argument('--v21-actual-sha',required=True);args=parser.parse_args()
V21=args.v21_actual_sha;assert re.fullmatch('[a-f0-9]{64}',V21)
pin(S,H);assert S.stat().st_size==10902 and S.read_text().splitlines()[0]=='import WiderHardData11570V21'
p=P/'guard-hard-n11570-data-v21.py';pin(p,P21)
q=subprocess.run([os.sys.executable,str(p),'preflight'],check=True,capture_output=True,text=True,timeout=12)
assert q.stdout.startswith('PREFLIGHT ') and len(q.stdout.splitlines())==1
f=json.loads(q.stdout[10:]);assert f['pinnedCoreActualSHA']==CQ and f['referencePrefixLedgerSHA']==PL
a=js(D/'hard-n11570-data-v21.local.actual.json',V21)
assert a['strictTrustedExactPrerequisitesOnly'] and a['exit']==0 and a['guard'] is None and not a['diagnostics']
ALLOWED={'propext','Classical.choice','Quot.sound'}
assert a['source']==f['source'] and a['exactNumericalInputSHA']==NA and a['caseIndex']==11570 and a['cutoff']==751805
assert set(a['parsedAudits'])==set(f['expectedAudits']) and all(set(z)<=ALLOWED for z in a['parsedAudits'].values())
assert a['newH2Cases']==0 and not a['officialStockVerified']
pin(D/'hard-n11570-data-v21.local.log',a['rawSHA256'])
assert len(a['resultingArtifacts'])==1
va=a['resultingArtifacts'][0];assert va[0]=='WiderHardData11570V21.olean';EB=D/va[0]
assert EB.stat().st_size==va[1];pin(EB,va[2]);pin(CB,coreHash);assert CB.stat().st_size==6028464
L=js(P/'h2-verified-prefix-ledger-6816.actual.json',PL)
assert L['range']==[4501,11316] and L['total']==6816 and L['registeredH2Total']==27004 and L['verifiedUniqueCases']==6817
m=js(P/'hard-n11570-v21-v22.static.json',W);b=js(P/'hard-n11570-modular-wheel-v1.static.json',NA)
assert b['originalStreamTotals']=={'admissibleCells':4838,'rawCells':9669,'slices':80} and m['originalStreamTotals']==b['originalStreamTotals']
assert m['perWheelAndFinalSource']['source']==[S.name,10902,H]
bounds=[]
labs=b['eligibleRankOrder']
assert labs==[551,203,87,133]
for i,v in enumerate(b['originalStreams']):
    rank=v['rank'];s,a0=v['s'],v['a'];assert rank==labs[i//2] and s==4*rank and a0==[1,2*rank-1][i%2]
    lo,hi,dp,n=v['lo'],v['hi'],v['depth'],len(v['modularSlices'])
    assert lo==max(0,(1001-a0)//s+1) and hi==max(0,(751805-a0)//s+1)
    assert n==(hi-lo+2**dp-1)//2**dp and v['admissible']==sum(x[1] for x in v['modularSlices'])
    bounds.append([rank,a0,s,lo,hi,dp,n,v['admissible']])
assert len(bounds)==8 and sum(q[-2] for q in bounds)==80 and sum(q[-1] for q in bounds)==4838
assert 'theorem actualComparison : (Nat.fib 11570).totient ≠ (Nat.fib 11571).totient :=' in S.read_text()
expected=m['perWheelAndFinalSource']['expectedAudits']
want={NS+'.'+x for x in re.findall(r'^#print axioms (\w+)$',S.read_text(),re.M)}
assert len(want)==34 and sorted(want)==expected
libs=[D,C,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
env=dict(os.environ,PATH=str(TL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
mem=lambda:int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
cap,floor,ready,deadline=3670016,1572864,6291456,90
base={'scope':'Only the exact original comparison n11570, from an original checked cofactor, all original wheel progressions and remaining row facts; never official stock.',
      'source':[S.name,10902,H],'caseIndex':11570,'cutoff':751805,'exactNumericalInputSHA':NA,'parentStagePlanSHA':W,
      'pinnedV21ActualSHA':V21,'pinnedV21Artifact':va,
      'pinnedCoreActualSHA':CQ,'pinnedCoreArtifact':[CB.name,6028464,coreHash],'wheelStreamBounds':bounds,'wheelTerms':4838,'uniqueSlices':80,
      'referencePrefixLedgerSHA':PL,'contiguousCountUnchanged':6816,'priorUniqueH2Cases':6817,
      'toolchain':f['toolchain'],'capKiB':cap,'floorKiB':floor,'requiredStartKiB':ready,'deadlineSec':deadline,'expectedAudits':sorted(want)}
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem()),sort_keys=True),flush=True)
if args.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_HARD_ROW11570_V22_ALLOCATED')=='yes'
bin=D/(NS+'.olean');log=D/'hard-n11570-row-v22.local.log';res=D/'hard-n11570-row-v22.local.actual.json'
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
  strictTrustedExactFullOriginalRow=g,newDisjointH2Cases=int(g),officialStockVerified=False)
with res.open('x') as h:json.dump(z,h,indent=2,sort_keys=True);h.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(res),flush=True)
print('RAW_TAIL',raw[-4500:],flush=True)
raise SystemExit(0 if g else 1)
