"""Verify only the exact original n11570 modular prerequisites with a warm kernel."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
R=P.parents[1];FC=R/'toolchain/formal-conjectures';PK=FC/'.lake/packages';TL=R/'toolchain/lean-4.33.1-linux/bin'


NS='WiderHardData11570V21';S=D/(NS+'.lean')
H='0033e67922e20e3ad11479e73155f1f27872227971645879022ddb694577a95c'
GV18='d6084548cac86d8309ef9a85dbd6e0c60dfa66d1636e3ac975d015dfa7f8f313'
W='a0fae482a2a98332029bd7313effcd10d15d69b0ebf4f4104a5c6612a269ce40'
NA='296e4c552859a6b86f3ad77b730936a06c04b8b3f3bf54800eb7c3f59f7e6241'
PL='db4dd49ac3b7c5ea31ea51f1bbcb8ac58d0571bfbc5a6a6a73757710d470707e'
CQ='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
coreHash='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
CB=C/'WiderH2AdaptiveDevCore.olean'
sha=lambda q:sha256(q.read_bytes()).hexdigest()
def pin(q,h):assert not q.is_symlink() and sha(q)==h,q.name
def js(q,h):pin(q,h);return json.loads(q.read_bytes())
pin(S,H);assert S.stat().st_size==8633 and S.read_text().splitlines()[0]=='import WiderWheelEligible29204V13'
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
L=js(P/'h2-verified-prefix-ledger-6816.actual.json',PL)
assert L['range']==[4501,11316] and L['total']==6816 and L['registeredH2Total']==27004 and L['verifiedUniqueCases']==6817
baseRow=D/'WiderH2Segment11317.lean'
pin(baseRow,'2dbe18cde1b1f4ab272228cc91c8529e452a417890a7298bf0600c5a4339d0cb')
orig=re.search(r'⟨11570,751805,true,.*?⟩',baseRow.read_text()).group()
current=re.search(r'⟨11570,751805,true,.*?⟩',S.read_text()).group();assert orig==current
m=js(P/'hard-n11570-v21-v22.static.json',W);b=js(P/'hard-n11570-modular-wheel-v1.static.json',NA)
assert m['modularArithmeticReplaySHA256']==NA and b['caseIndex']==11570 and b['lowerIndex']==11571 and b['cutoff']==751805
assert b['eligibleRankOrder']==[551,203,87,133] and b['threshold']==167 and b['divisorBits']==115
assert b['modularSmalls']==13 and b['smallModulusBits']<=262 and b['maxWheelModulusBits']==1570
assert b['originalStreamTotals']=={'admissibleCells':4838,'rawCells':9669,'slices':80} and m['originalStreamTotals']==b['originalStreamTotals']
assert m['dataSource']['source']==[S.name,8633,H]
expected=m['dataSource']['expectedAudits']
want={NS+'.'+x for x in re.findall(r'^#print axioms (\w+)$',S.read_text(),re.M)}
assert len(want)==21 and sorted(want)==expected
ALLOWED={'propext','Classical.choice','Quot.sound'}
libs=[D,C,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
env=dict(os.environ,PATH=str(TL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
mem=lambda:int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
cap,floor,ready,deadline=3407872,1572864,6291456,75
parser=argparse.ArgumentParser();parser.add_argument('phase',choices=('preflight','fixture'));args=parser.parse_args()
base={'scope':'Original n11570 row prerequisites only: exact modular old cofactor, original small gate, eligible-rank bridge, exact prime lists and gap; no whole wheel or H2 comparison.',
      'source':[S.name,8633,H],'caseIndex':11570,'cutoff':751805,'exactNumericalInputSHA':NA,'parentStagePlanSHA':W,
      'pinnedCoreActualSHA':CQ,'pinnedCoreArtifact':[CB.name,6028464,coreHash],'genericEligibleArtifact':eligibleArtifact,
      'referencePrefixLedgerSHA':PL,'toolchain':f['toolchain'],'capKiB':cap,'floorKiB':floor,
      'requiredStartKiB':ready,'deadlineSec':deadline,'expectedAudits':sorted(want)}
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem()),sort_keys=True),flush=True)
if args.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_HARD_DATA11570_V21_ALLOCATED')=='yes'
bin=D/(NS+'.olean');log=D/'hard-n11570-data-v21.local.log';res=D/'hard-n11570-data-v21.local.actual.json'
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
  strictTrustedExactPrerequisitesOnly=g,newH2Cases=0,officialStockVerified=False)
with res.open('x') as h:json.dump(z,h,indent=2,sort_keys=True);h.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(res),flush=True)
print('RAW_TAIL',raw[-4500:],flush=True)
raise SystemExit(0 if g else 1)
