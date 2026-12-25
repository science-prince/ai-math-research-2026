"""One local exact hard-row run, measure each printed gate without changing it."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
R=P.parents[1];FC=R/'toolchain/formal-conjectures';PK=FC/'.lake/packages';TL=R/'toolchain/lean-4.33.1-linux/bin'
NS='WiderHardCase29204V1';S=D/(NS+'.lean')
H='7f796c93199285d5af4e09564c8a4511536fc66b6bc9fbe16bb551ede9bac493'
A='e6ffa80b70912a3798c1201708abc69f46acfd7f367a7051de99ab76ac7fb54e'
CO='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
CB='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
CH='da5da65436d98bab8890b456428563bb897365b0b3852f8a5cb06dacbe1988f6'
PL='8b44bbdb1f3ae1b037609f5ed00912b8ee249091ea03da42e72b0e7b5d97e528'
B=C/'WiderH2AdaptiveDevCore.olean'
stages=['boundGate','primeGate','smallGate','wheelGate','gapGate','certified']
want={NS+'.'+s for s in stages};allowed={'propext','Classical.choice','Quot.sound'}
sha=lambda q:sha256(q.read_bytes()).hexdigest()
def pin(q,h):assert sha(q)==h,q.name
def js(q,h):pin(q,h);return json.loads(q.read_bytes())
assert S.stat().st_size==1418 and sha(S)==H and S.read_text().splitlines()[0]=='import WiderH2AdaptiveDevCore'
pin(P/'prepare-hard-n29204-v1.py','6ddfada575fc912fa70ad2f74a25849f52f5cfb23e7d925c82e568834c3806fe')
a=js(P/'hard-n29204-v1-static.raw.log',A)
assert a['source']==[S.name,1418,H] and a['caseWindow']==[29204,29204] and a['exactRow'][:3]==[29204,1793133,29204]
assert a['exactAPCellsBeforeWheel']==48602 and a['exactCheckedWheelCells']==20982 and a['staticApproximateAPProxy']==48632
led=js(P/'h2-verified-prefix-ledger-6304.actual.json',PL)
assert led['range']==[4501,10804] and led['total']==6304 and led['registeredH2Total']==27004
co=js(C/'core.restored.local.actual.json',CO)
assert co['exit']==0 and co['guard'] is None and co['reproducedPreviousArtifact'] and co['trustedLocalOnly']
assert co['resultingArtifacts']==[[B.name,6028464,CB]] and B.stat().st_size==6028464 and not B.is_symlink()
pin(B,CB);pin(C/'core.restored.local.log',co['rawSHA256']);pin(C/'WiderH2AdaptiveDevCore.lean',co['source'][2])
ca=js(P/'targeted-v75-cache-v1.actual.json',CH)
assert ca['exit']==0 and not ca['guard'] and ca['allNamedArtifactsPresent'] and len(ca['presentAfter'])==7
for n,dig,h in ca['presentAfter']:
    o=PK/'mathlib/.lake/build/lib/lean'/(n.replace('.','/')+'.olean')
    assert o.stat().st_size==dig;pin(o,h)
m=js(FC/'lake-manifest.json',ca['pinManifestSHA256'])
libs=[C,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
env=dict(os.environ,PATH=str(TL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
def head(d):return subprocess.check_output(['git','-C',str(d),'rev-parse','--verify','HEAD'],env=env,text=True,timeout=8).strip()
assert head(FC)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert len(m['packages'])==9 and all(head(PK/r['name'])==r['rev'] for r in m['packages'])
tool=subprocess.check_output([str(TL/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert tool.startswith('Lean (version 4.33.1,') and '819816b2' in tool
mem=lambda:int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
cap,floor,ready,deadline=4456448,1572864,6291456,150
parser=argparse.ArgumentParser();parser.add_argument('phase',choices=('preflight','hard'));args=parser.parse_args()
base={'scope':'Single heavy local residual profiling, no official stock and no change to contiguous prefix.',
      'source':[S.name,1418,H],'caseWindow':[29204,29204],'verifiedCoreActualSHA':CO,'verifiedCoreArtifact':co['resultingArtifacts'][0],
      'inputAuditSHA':A,'priorLedgerSHA':PL,'contiguousTotalUnchanged':6304,'toolchain':tool,'capKiB':cap,
      'floorKiB':floor,'requiredStartKiB':ready,'deadlineSec':deadline,'expectedAudits':sorted(want)}
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem()),sort_keys=True),flush=True)
if args.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_HARD_29204_ALLOCATED')=='yes'
bin=D/(NS+'.olean');log=D/'hard-n29204-v1.local.log';res=D/'hard-n29204-v1.local.actual.json'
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
au={k:[v.strip() for v in b.split(',') if v.strip()] for k,b in hits}
di=[l for l in raw.splitlines() if re.search(r'\b(warning|error):',l,re.I)]
b=[bin.name,bin.stat().st_size,sha(bin)] if bin.is_file() and not bin.is_symlink() else None
g=q.returncode==0 and stop is None and not di and set(au)==want and len(hits)==len(want) and all(set(v)<=allowed for v in au.values()) and b is not None and sha(S)==H and sha(B)==CB
z=dict(base,actualElapsedSec=round(time.monotonic()-t,3),actualPeakRSSKiB=peak,minAvailableKiB=low,startAvailableKiB=first,
  guard=stop,exit=q.returncode,diagnostics=di,parsedAudits=au,axMarkerFirstObservedSecAndRSSKiB=observed,
  resultingArtifacts=[b] if b else [],rawBytes=log.stat().st_size,rawSHA256=sha(log),
  strictTrustedNoncontiguousOnly=g,noncontiguousNewCases=1 if g else 0,officialStockVerified=False)
with res.open('x') as h:json.dump(z,h,indent=2,sort_keys=True);h.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(res),flush=True)
print('RAW_TAIL',raw[-4500:],flush=True)
raise SystemExit(0 if g else 1)
