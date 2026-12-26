"""Check one bounded matched old/new ordinary-memo phase on previously covered inputs."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
R=P.parents[1];FC=R/'toolchain/formal-conjectures';PK=FC/'.lake/packages';TL=R/'toolchain/lean-4.33.1-linux/bin'


MF='8a7d3d0794e004ff4ffa832352e9e1dec1bba0d8512a0f422f3e99096f4f7736'
V3='29291c42ece38e332cdbb0a6e6dbc1e797c76d79d6319d31f289f5fb5a2e0c8c'
V3G='b9de31b2947827ebb97e50d044c819c630d5e8c619ca9d719295e3522b7f0d06'
previous='4bfa9c205ea92b1cd57a1d845c22e90f5ac7b2628b4c179957345e10aa9f1a2e'
sha=lambda q:sha256(q.read_bytes()).hexdigest()
def pin(q,h):assert not q.is_symlink() and sha(q)==h,q.name
def js(q,h):pin(q,h);return json.loads(q.read_bytes())
parser=argparse.ArgumentParser();parser.add_argument('phase',choices=('preflight','run'))
parser.add_argument('--job',required=True,choices=('new',))
parser.add_argument('--data-actual-sha');args=parser.parse_args()
g=P/'guard-ordinary-memo-v3.py';pin(g,V3G)
q=subprocess.run([os.sys.executable,str(g),'preflight'],check=True,capture_output=True,text=True,timeout=12)
assert q.stdout.startswith('PREFLIGHT ') and len(q.stdout.splitlines())==1
f=json.loads(q.stdout[10:])
CORE=f['pinnedCoreArtifact'];CB=C/CORE[0]
pin(CB,CORE[2]);assert CB.stat().st_size==CORE[1]
v=js(D/'ordinary-memo-v3.local.actual.json',V3)
assert v['strictTrustedGenericAdapterOnly'] and v['exit']==0 and v['guard'] is None and not v['diagnostics']
pin(D/'ordinary-memo-v3.local.log',v['rawSHA256'])
ma=js(P/'h2-ordinary-memo-matched-v4.static.json',MF)
assert ma['dimensions']==[126,88,38] and ma['excludedResidualIndices']==[11084,11131] and ma['importListsEqual']
assert ma['proofAdapterActualSHA']==V3 and ma['proofAdapterArtifact']==v['resultingArtifacts'][0]
vb=ma['proofAdapterArtifact'];Vb=D/vb[0];assert Vb.stat().st_size==vb[1];pin(Vb,vb[2])
r=js(D/'seventh-restored.local.actual.json',previous);assert r['trustedLocalOnly'] and r['caseWindow']==[10805,11316]
assert r['exit']==0 and r['guard'] is None and not r['officialStockVerified']
for k,(name,sz,g) in ma['source'].items():
    j=D/name;assert j.stat().st_size==sz;pin(j,g)
    if k!='data':
        assert [x for x in j.read_text().splitlines() if x.startswith('import ')]==ma['matchedImports']
data=D/ma['source']['data'][0]
ranks=re.findall(r'^\s*⟨([0-9]+),([0-9]+),\[([^\]]*)\]⟩',data.read_text(),re.M)
rout=P/'h2-route-4501-31504-v1.bin'
pin(rout,'276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4')
rout=rout.read_bytes()
assert [(int(n),int(k)) for n,k,_ in ranks]==[(n,rout[n-4501]) for n in range(11061,11189) if n not in ma['excludedResidualIndices']]
assert len(ranks)==126 and sum(int(k)<2 for _,k,_ in ranks)==88
da=None
if args.job!='data':
    assert re.fullmatch('[a-f0-9]{64}',args.data_actual_sha or '')
    b=js(D/'ordinary-memo-v3-match-data.local.actual.json',args.data_actual_sha)
    assert b['strictTrustedMatchedKnownStage'] and b['exit']==0 and b['guard'] is None and not b['diagnostics']
    assert b['source']==ma['source']['data'] and not b['parsedAudits'] and b['job']=='data'
    pin(D/'ordinary-memo-v3-match-data.local.log',b['rawSHA256'])
    assert len(b['resultingArtifacts'])==1
    da=b['resultingArtifacts'][0];assert da[0]=='WiderH2MemoKnownDataV1.olean'
    assert (D/da[0]).stat().st_size==da[1];pin(D/da[0],da[2])
else: assert not args.data_actual_sha
name,nb,H=ma['source'][args.job];S=D/name;NS=S.stem
want={NS+'.'+k for k in re.findall(r'^#print axioms (\w+)$',S.read_text(),re.M)}
assert len(want)==dict(data=0,old=8,new=17)[args.job]
ALLOWED={'propext','Classical.choice','Quot.sound'}
libs=[D,C,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
env=dict(os.environ,PATH=str(TL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
mem=lambda:int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
cap,floor,ready,deadline=3407872,1572864,6291456,(45 if args.job=='data' else 75)
old=js(D/'ordinary-memo-v3-match-old.local.actual.json',ma['oldMatchingActualSHA'])
assert old['strictTrustedMatchedKnownStage'] and old['exit']==0 and old['guard'] is None and not old['diagnostics']
assert old['source']==ma['source']['old'] and old['matchedScopeSHA']==ma['previousMatchedScopeSHA'] and old['pinnedSharedDataArtifact']==da
assert old['pinnedMemoArtifact']==vb and old['pinnedDataActualSHA']==args.data_actual_sha
pin(D/'ordinary-memo-v3-match-old.local.log',old['rawSHA256'])
assert len(old['resultingArtifacts'])==1
ob=old['resultingArtifacts'][0];assert (D/ob[0]).stat().st_size==ob[1];pin(D/ob[0],ob[2])
base={'scope':'One matched bench phase for already proved ordinary cases; no H2 increment. Matched proof timings include actual rank checks, same dataset and imports.',
      'source':[name,nb,H],'job':args.job,'pinnedOldComparableActualSHA':ma['oldMatchingActualSHA'],'matchedScopeSHA':MF,'pinnedMemoActualSHA':V3,'refsIncludingKnownRows':previous,
      'pinnedMemoArtifact':vb,'pinnedSharedDataArtifact':da,'pinnedDataActualSHA':args.data_actual_sha,
      'pinnedCoreActualSHA':f['pinnedCoreActualSHA'],'pinnedCoreArtifact':CORE,
      'matchedOrdinaryRows':126,'matchedBasicRows':88,'matchedDyadicRows':38,'toolchain':f['toolchain'],
      'capKiB':cap,'floorKiB':floor,'requiredStartKiB':ready,'deadlineSec':deadline,'expectedAudits':sorted(want)}
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem()),sort_keys=True),flush=True)
if args.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_ORDINARY_MEMO_V4_MATCHED_ALLOCATED')==args.job
bin=D/(NS+'.olean');log=D/('ordinary-memo-v4-match-'+args.job+'.local.log');res=D/('ordinary-memo-v4-match-'+args.job+'.local.actual.json')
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

g=q.returncode==0 and stop is None and not di and set(au)==want and len(hits)==len(want) and all(set(a)<=ALLOWED for a in au.values()) and b is not None and sha(S)==H and sha(CB)==CORE[2] and sha(Vb)==vb[2]
if da is not None:g=g and sha(D/da[0])==da[2]
z=dict(base,actualElapsedSec=round(time.monotonic()-t,3),actualPeakRSSKiB=peak,minAvailableKiB=low,startAvailableKiB=first,
  guard=stop,exit=q.returncode,diagnostics=di,parsedAudits=au,axMarkerFirstObservedSecAndRSSKiB=observed,
  resultingArtifacts=[b] if b else [],rawBytes=log.stat().st_size,rawSHA256=sha(log),
  strictTrustedMatchedKnownStage=g,newH2Cases=0,officialStockVerified=False)
with res.open('x') as h:json.dump(z,h,indent=2,sort_keys=True);h.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(res),flush=True)
print('RAW_TAIL',raw[-4500:],flush=True)
raise SystemExit(0 if g else 1)
