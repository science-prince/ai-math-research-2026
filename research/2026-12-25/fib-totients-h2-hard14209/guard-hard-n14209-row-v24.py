"""Verify one exact original n14209 comparison through bounded modular certificates."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
R=P.parents[1];FC=R/'toolchain/formal-conjectures';PK=FC/'.lake/packages';TL=R/'toolchain/lean-4.33.1-linux/bin'


NS='WiderHard14209V24';S=D/(NS+'.lean')
H='86b22067a1ebca10f85bf7b0bfd071aaf1441d441f3f8bad4db5bde9ae2f0f61'
GV18='d6084548cac86d8309ef9a85dbd6e0c60dfa66d1636e3ac975d015dfa7f8f313'
NA='a3f39a97833e73e551f7719774db8c6854a02765f7ed6edd3c54e9d25fee1ebe'
PL='a463ce57e74d7001eb0d46b0e876ffa799cfcc8657218027933ef2db40b375e8'
CQ='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
coreHash='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
CB=C/'WiderH2AdaptiveDevCore.olean'
sha=lambda q:sha256(q.read_bytes()).hexdigest()
def pin(q,h):assert not q.is_symlink() and sha(q)==h,q.name
def js(q,h):pin(q,h);return json.loads(q.read_bytes())
pin(S,H);assert S.stat().st_size==18092 and S.read_text().splitlines()[0]=='import WiderWheelEligible29204V13'
p=P/'guard-hard-n29204-row-v18.py';pin(p,GV18)
q=subprocess.run([os.sys.executable,str(p),'preflight'],check=True,capture_output=True,text=True,timeout=12)
assert q.stdout.startswith('PREFLIGHT ') and len(q.stdout.splitlines())==1
f=json.loads(q.stdout[10:]);assert f['verifiedCoreActualSHA']==CQ
earlier=js(D/'hard-n29204-wheel-eligible-v13.local.actual.json','97a1e8689bec669d5292e75a4059f74906c52c4d38cdee44f37794f48fa9af96')
assert earlier['strictTrustedEligibleAndEightSlicesOnly'] and earlier['exit']==0 and earlier['guard'] is None
eligibleArtifact=earlier['resultingArtifacts'][0]
assert eligibleArtifact==['WiderWheelEligible29204V13.olean',199648,'89f71d632108313c15360d50360c506a8b4e3be6345977cd276e8b4a2ccc81d2']
EB=D/eligibleArtifact[0];assert EB.stat().st_size==eligibleArtifact[1];pin(EB,eligibleArtifact[2])
pin(CB,coreHash);assert CB.stat().st_size==6028464
L=js(P/'h2-verified-prefix-ledger-9376.actual.json',PL)
assert L['range']==[4501,13876] and L['total']==9376 and L['registeredH2Total']==27004 and L['verifiedUniqueCases']==9377
hard='77e052be0d1712bff55d14843b9c273ad2da7b819b83405a6b61a521cae527cd'
assert L['disjointEvidence'][0]['actualSHA256']==hard and L['disjointEvidence'][0]['interval']==[29204,29204]
baseRow=D/'WiderH2Segment13877.lean'
pin(baseRow,'068bcf31cf14faecf8f431ac2609ff027527ea834a731c75c1b70f1b05f2f317')
orig=re.search(r'⟨14209,104905,true,.*?⟩',baseRow.read_text()).group()
current=re.search(r'⟨14209,104905,true,.*?⟩',S.read_text()).group();assert orig==current
m=js(P/'hard-n14209-v24.static.json',NA)
assert m['caseIndex']==14209 and m['lowerIndex']==14210 and m['cutoff']==104905 and m['gapExponent']==2
assert m['eligibleRankOrder']==[29,35,49] and m['threshold']==134 and m['divisorBits']==92
assert m['modularSmalls']==13 and m['smallModulusBits']==223 and m['maxWheelModulusBits']==1289
assert m['originalStreamTotals']=={'admissibleCells':3984,'rawCells':8670,'slices':70}
assert m['source']==[S.name,18092,H] and m['hardMarkerSource']==[baseRow.name,14657,sha(baseRow)]
assert m['exactOldRowLiteralSHA']==sha256(current.encode()).hexdigest() and m['verifiedCasesAdded']==0
expected=m['expectedAudits']
want=[]; active=None
for line in S.read_text().splitlines():
    if line.startswith('namespace '):active=line.split()[1]
    elif line.startswith('#print axioms '):want.append(active+'.'+line.split()[2])
assert len(want)==len(set(want))==51 and sorted(want)==expected
want=set(want)
assert 'WiderHardWheel14209V24.actualComparison' in want
ALLOWED={'propext','Classical.choice','Quot.sound'}
libs=[D,C,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
env=dict(os.environ,PATH=str(TL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
mem=lambda:int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
cap,floor,ready,deadline=3670016,1572864,6291456,90
parser=argparse.ArgumentParser();parser.add_argument('phase',choices=('preflight','fixture'));args=parser.parse_args()
base={'scope':'One exact original n14209 comparison: all original cofactor/prime/gap gates and six wheel streams unchanged. Not an official H2 proof.',
      'source':[S.name,18092,H],'caseIndex':14209,'cutoff':104905,'exactNumericalInputSHA':NA,'caseWindow':[14209,14209],
      'originalStreams':m['originalStreamTotals'],'originalRowLiteralSHA':m['exactOldRowLiteralSHA'],'disjointN29204ActualSHA':hard,
      'pinnedCoreActualSHA':CQ,'pinnedCoreArtifact':[CB.name,6028464,coreHash],'genericEligibleArtifact':eligibleArtifact,
      'referencePrefixLedgerSHA':PL,'toolchain':f['toolchain'],'capKiB':cap,'floorKiB':floor,
      'requiredStartKiB':ready,'deadlineSec':deadline,'expectedAudits':sorted(want)}
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem()),sort_keys=True),flush=True)
if args.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_HARD14209_V24_ALLOCATED')=='yes'
bin=D/(NS+'.olean');log=D/'hard-n14209-row-v24.local.log';res=D/'hard-n14209-row-v24.local.actual.json'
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

g=q.returncode==0 and stop is None and not di and set(au)==want and len(hits)==len(want) and all(set(a)<=ALLOWED for a in au.values()) and b is not None and sha(S)==H and sha(CB)==coreHash and sha(EB)==eligibleArtifact[2]
z=dict(base,actualElapsedSec=round(time.monotonic()-t,3),actualPeakRSSKiB=peak,minAvailableKiB=low,startAvailableKiB=first,
  guard=stop,exit=q.returncode,diagnostics=di,parsedAudits=au,axMarkerFirstObservedSecAndRSSKiB=observed,
  resultingArtifacts=[b] if b else [],rawBytes=log.stat().st_size,rawSHA256=sha(log),
  strictTrustedFullOriginalRow=g,noncontiguousNewCases=int(g),verifiedContiguousUnchanged=9376,verifiedUniqueCasesAfter=9377+int(g),officialStockVerified=False)
with res.open('x') as h:json.dump(z,h,indent=2,sort_keys=True);h.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(res),flush=True)
print('RAW_TAIL',raw[-4500:],flush=True)
raise SystemExit(0 if g else 1)
