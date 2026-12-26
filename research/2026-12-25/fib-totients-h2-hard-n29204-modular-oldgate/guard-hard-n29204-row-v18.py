"""One original hard residual comparison using physically verified local Lean imports."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
R=P.parents[1];FC=R/'toolchain/formal-conjectures';PK=FC/'.lake/packages';TL=R/'toolchain/lean-4.33.1-linux/bin'
NS='WiderHardRow29204V18';S=D/(NS+'.lean')
H='9e31de51c0d161de028ccc2eea2873f9fec68dd2563838945b7f04814469c16a'
H17='7309bed74a36cea5408d77da2400392dadf3cf04fabebb8f2eb08b1cf260aea3'
V17='2284e17d43726e7ed15ca603651c72ec104234ec590f7a1206206c0c5f6e6990'
WA='28d410740ab9f18eecdf2444553ad6058d6fb29d62670c898ecf9f76f518aa98'
WL='f86388c54e153c1cd0911e6f82652c20c7df6b2cc4b7cc9d25be74787e1d1d49'
BASE='d37318aaa484edd39c10bea81546547a1ac30098776550ef3c387a5348236c17'
ALLOWED={'propext','Classical.choice','Quot.sound'}
AUX=['actualOriginalPrimeLists','actualOriginalWheel','actualComparison'];want={NS+'.'+a for a in AUX}
sha=lambda q:sha256(q.read_bytes()).hexdigest()
def pin(q,h):assert not q.is_symlink() and sha(q)==h,q.name
def js(q,h):pin(q,h);return json.loads(q.read_bytes())
pin(S,H); assert S.stat().st_size==1103
g=D.parent/'guard-hard-n29204-wheel-stream49minus-v17.py';pin(g,H17)
stage=subprocess.run([os.sys.executable,str(g),'preflight'],check=True,capture_output=True,text=True,timeout=12)
assert len(stage.stdout.splitlines())==1 and stage.stdout.startswith('PREFLIGHT ')
prior=json.loads(stage.stdout[10:])
assert prior['contiguousTotalUnchanged']==6304 and prior['wheelNumericReplaySHA']==WA
stock=js(D/'hard-n29204-v1.local.actual.json',BASE)
assert stock['guard']=='rss_cap' and stock['caseWindow']==[29204,29204] and not stock['resultingArtifacts']
assert set(stock['parsedAudits'])=={'WiderHardCase29204V1.boundGate','WiderHardCase29204V1.primeGate'}
src=D/stock['source'][0];pin(src,stock['source'][2])
dat=D/'WiderModularData29204V7.lean'
rd=lambda f:re.sub(r'\s+','',re.search(r'def r : Row := ⟨.*?⟩',f.read_text(),re.S).group())
assert rd(src)==rd(dat)
v=js(D/'hard-n29204-wheel-stream49minus-v17.local.actual.json',V17)
assert v['strictTrustedOneProgressionOnly'] and v['exit']==0 and v['guard'] is None and not v['diagnostics']
assert len(v['parsedAudits'])==38 and set(v['parsedAudits'])==set(prior['expectedAudits'])
assert v['noncontiguousNewCases']==0 and v['stream49MinusReplaySHA']==prior['stream49MinusReplaySHA']
assert all(set(q)<=ALLOWED for q in v['parsedAudits'].values())
pin(D/'hard-n29204-wheel-stream49minus-v17.local.log',v['rawSHA256'])
assert len(v['resultingArtifacts'])==1
mx=v['resultingArtifacts'][0]
assert mx==['WiderWheelStream49MinusV17.olean',152952,'39b6e4e26e4b370f016a9843aa57edde3e1bead82db75eb3ca11b0ed14d917c7']
proofs=[prior['previous49PlusArtifact'],mx,prior['previous149PlusArtifact'],prior['previous149MinusArtifact']]
assert [q[0] for q in proofs]==[m+'.olean' for m in [
    'WiderWheelStream49PlusV16','WiderWheelStream49MinusV17','WiderWheelStream149PlusV14','WiderWheelStream149MinusV15']]
assert S.read_text().splitlines()[:4]==['import '+q[0][:-6] for q in proofs]
assert v['previous49PlusArtifact']==proofs[0] and v['previous149PlusArtifact']==proofs[2] and v['previous149MinusArtifact']==proofs[3]
for name,n,dig in proofs:
    assert (D/name).stat().st_size==n;pin(D/name,dig)
repl=js(P/'hard-n29204-wheel-slices-v11-static.raw.log',WA)
assert repl['index']==29204 and repl['cutoff']==1793133
one=list(t for t in repl['results'] if t['sliceCells']==128 and t['sliceHeight']==7)
assert len(one)==1;one=one[0]
bounds=[[49,98,1,11,18298,15,143,8185,1358],[49,98,97,10,18297,15,143,8184,1373],[149,298,1,4,6018,13,47,2307,1187],[149,298,297,3,6017,13,47,2306,1180]]
assert one['streamBounds']==bounds and one['canonicalSliceDigest']==WL and one['blocks']==380
assert sum(x[6] for x in bounds)==380 and sum(x[7] for x in bounds)==one['wheelCells']==20982
for r,step,anchor,lo,hi,_,slices,_,_ in bounds:
    assert 2*r==step and anchor in [1,step-1]
    assert lo==(1002-anchor+step-1)//step and hi==(1793133-anchor)//step+1
    assert slices==(hi-lo+127)//128 and lo+128*(slices-1)<hi<=lo+128*slices
assert 'WiderWheelEligible29204V13.oldWheelByFour' in S.read_text()
assert 'theorem actualComparison : (Nat.fib 29204).totient ≠ (Nat.fib 29205).totient :=' in S.read_text()
libs=[D,C,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
env=dict(os.environ,PATH=str(TL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
mem=lambda:int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
cap,floor,ready,deadline=3670016,1572864,6291456,75
parser=argparse.ArgumentParser();parser.add_argument('phase',choices=('preflight','row'));args=parser.parse_args()
base={'scope':'Exact one original registered H2 comparison, n29204 only; not an H2 interval or official stock result.',
      'source':[S.name,1103,H],'caseWindow':[29204,29204],'originalRowByteNormalizedSHA':sha256(rd(src).encode()).hexdigest(),
      'negative49ActualSHA':V17,'positive49ActualSHA':prior['previous49PlusActualSHA'],
      'positive149ActualSHA':prior['previous149PlusActualSHA'],'negative149ActualSHA':prior['previous149MinusActualSHA'],
      'fourProgressionArtifacts':proofs,'originalWheelNumericReplaySHA':WA,'width128WheelDigest':WL,
      'streamBounds':bounds,'totalUniqueSlices':380,'originalAdmissibleTerms':20982,
      'originalSmallGateActualSHA':prior['verifiedV10OldGateActualSHA'],'originalGapActualSHA':prior['verifiedV11WheelBridgeActualSHA'],
      'originalBaselineActualSHA':BASE,'originalBaselineSource':stock['source'],'verifiedCoreActualSHA':prior['verifiedCoreActualSHA'],
      'priorLedgerSHA':prior['priorLedgerSHA'],'contiguousTotalUnchanged':6304,'toolchain':prior['toolchain'],'capKiB':cap,
      'floorKiB':floor,'requiredStartKiB':ready,'deadlineSec':deadline,'expectedAudits':sorted(want)}
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem()),sort_keys=True),flush=True)
if args.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_HARD_ROW29204_V18_ALLOCATED')=='yes'
bin=D/(NS+'.olean');log=D/'hard-n29204-row-v18.local.log';res=D/'hard-n29204-row-v18.local.actual.json'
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
g=q.returncode==0 and stop is None and not di and set(au)==want and len(hits)==len(want) and all(set(a)<=ALLOWED for a in au.values()) and b is not None and sha(S)==H
for name,n,dig in [*proofs,*(prior[x] for x in ('verifiedV13EligibleArtifact','verifiedV11WheelBridgeArtifact','verifiedV10OldGateArtifact','verifiedV9PrimeArtifact','verifiedV7DataArtifact','verifiedGenericArtifact'))]:
    g=g and (D/name).stat().st_size==n and sha(D/name)==dig
name,n,dig=prior['verifiedCoreArtifact'];g=g and (C/name).stat().st_size==n and sha(C/name)==dig
z=dict(base,actualElapsedSec=round(time.monotonic()-t,3),actualPeakRSSKiB=peak,minAvailableKiB=low,startAvailableKiB=first,
  guard=stop,exit=q.returncode,diagnostics=di,parsedAudits=au,axMarkerFirstObservedSecAndRSSKiB=observed,
  resultingArtifacts=[b] if b else [],rawBytes=log.stat().st_size,rawSHA256=sha(log),
  strictTrustedFullOriginalRow=g,noncontiguousNewCases=int(g),officialStockVerified=False)
with res.open('x') as h:json.dump(z,h,indent=2,sort_keys=True);h.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(res),flush=True)
print('RAW_TAIL',raw[-4500:],flush=True)
raise SystemExit(0 if g else 1)
