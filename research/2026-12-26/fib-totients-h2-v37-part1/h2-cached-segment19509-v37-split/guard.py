"""One V37 subwindow at a time. Freeze and check exact preceding receipts first."""
from hashlib import sha256
from pathlib import Path
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
D=Path(__file__).resolve().parent
P=D.parent
R=P.parents[1]
F=R/'toolchain/formal-conjectures'
T=R/'toolchain/lean-4.33.1-linux/bin'
K=F/'.lake/packages'
C=P/'h2-local-adaptive-core-v75'
L0='fb855a6bba9d10acab456830266d37632995f4909372fafab13cdec36a06c95b'
V36='dd00bee79d3a1817251ca631b8b05a2cb0b2b442d7b2d583c8a46098364266a3'
A='ba0e34cb6bfc2cb9dde816e0d77625e2e3a81ae4c34b0f76f0ea3835f4938ead'
PACK='b31daa29ea74016d0745beb76c411c1c813b3458b87c051f42652f6a65a33817'
CORE='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
CB=C/'WiderH2AdaptiveDevCore.olean'
CS='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):
    assert p.is_file() and not p.is_symlink() and sha(p)==h,p
    return p
def j(p,h):return json.loads(pin(p,h).read_bytes())
def mem():return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def competing():
    for p in psutil.process_iter(['name','status']):
        try:
            n=p.info['name'] or ''
            if n in ('lean','lean4','lake') and p.info['status']!='zombie':return True
        except psutil.Error:pass
    return False
def physical(path,receipt):
    name,size,h=receipt
    p=pin(path/name,h)
    assert p.stat().st_size==size
    return p
a=argparse.ArgumentParser()
a.add_argument('action',choices=('preflight','verify'))
a.add_argument('--part',type=int,required=True,choices=(1,2,3,4))
a.add_argument('--allocated',type=int,choices=(1,2,3,4))
args=a.parse_args()
z=j(D/'STATIC-MANIFEST.json',PACK)
assert z['priorLedgerSHA256']==L0 and z['pinnedArithmeticSHA256']==A and z['exactRowCount']==512
assert [v['range'] for v in z['parts']]==[[19509,19572],[19573,19636],[19637,19700],[19701,20020]]
assert [sum(v['admittedTestCounts']) for v in z['parts']]==[3762,2763,1751,426]
old=j(P/'h2-verified-prefix-ledger-15008-with-18151-and-30428-and-31310.actual.json',L0)
assert old['range']==[4501,19508] and old['total']==15008 and old['verifiedUniqueCases']==15011
assert sorted(r['interval'][0] for r in old['disjointEvidence'])==[29204,30428,31310]
v36=j(P/'h2-cached-segments-v79/WiderH2Segment18997-V36.local.actual.json',V36)
assert v36['range']==[18997,19508] and v36['strictOriginalWindowVerified'] and v36['exit']==0 and v36['guard'] is None
oldProof=physical(P/'h2-cached-segments-v79',v36['resultingArtifacts'][0])
assert old['evidence'][-1]['originalActualSHA256']==V36
cc=j(C/'core.restored.local.actual.json',CORE)
assert cc['exit']==0 and cc['trustedLocalOnly'] and cc['reproducedPreviousArtifact'] and cc['guard'] is None and cc['resultingArtifacts']==[[CB.name,6028464,CS]]
pin(CB,CS)
arith=j(P/'audit-restored-v37-v79-inputs-v5.raw.json',A)
assert arith['priorLedgerSHA256']==L0 and arith['range']==[19509,20020] and arith['residualCoprimeProbes']==8702
assert arith['sourceSHA256']==z['source'][2] and arith['words']==16
pin(P/'h2-cached-segments-v79'/z['source'][0],z['source'][2])
w=z['parts'][args.part-1]
lo,hi=w['range']
S=physical(D,w['source'])
scopeAudit=w['proof']
allowed={'propext','Classical.choice','Quot.sound'}
earlier=[]
end=19508
for i in range(1,args.part):
    p=D/f'part{i}.local.actual.json'
    q=json.loads(p.read_bytes())
    expected=z['parts'][i-1]
    assert q['strictOriginalSubwindowVerified'] and q['part']==i and q['exit']==0 and q['guard'] is None and not q['diagnostics']
    assert q['source']==expected['source'] and q['range']==expected['range'] and q['splitManifestSHA']==PACK and q['priorCoverageLedgerSHA']==L0
    assert q['parsedAudits'].keys()=={expected['proof']} and set(next(iter(q['parsedAudits'].values())))<=allowed
    assert q['range'][0]==end+1 and q['uniqueAfter']==15011+q['range'][1]-19508
    end=q['range'][1]
    physical(D,q['resultingArtifacts'][0]);pin(D/f'part{i}.local.log',q['rawSHA256'])
    earlier.append([i,sha(p),q['range']])
assert end+1==lo
paths=[D,C,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())]
env=dict(os.environ,PATH=str(T)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,paths)),GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
ver=subprocess.check_output([str(T/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert ver.startswith('Lean (version 4.33.1,') and '819816b2' in ver
cap,floor,ready,limit=4456448,1572864,6291456,180
base=dict(scope='One strict exact V37 subwindow, no official H2 verdict.',part=args.part,source=w['source'],range=w['range'],
          probes=sum(w['admittedTestCounts']),expectedAudit=scopeAudit,splitManifestSHA=PACK,priorCoverageLedgerSHA=L0,
          pinnedCoreActualSHA=CORE,pinnedV36ActualSHA=V36,previousSubwindowEvidence=earlier,toolchain=ver,
          capKiB=cap,floorKiB=floor,requiredStartKiB=ready,deadlineSec=limit)
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem(),existingCompiler=competing()),sort_keys=True),flush=True)
if args.action=='preflight':raise SystemExit(0)
assert args.allocated==args.part
J=D/f'part{args.part}.local.actual.json'
G=D/f'part{args.part}.local.log'
O=D/(S.stem+'.olean')
assert not any(p.exists() or p.is_symlink() for p in (J,G,O))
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
ok=q.returncode==0 and stop is None and not diags and len(hs)==1 and set(ax)=={scopeAudit} and set(ax[scopeAudit])<=allowed and oa is not None and sha(S)==w['source'][2] and sha(CB)==CS
current=hi if ok else end
out=dict(base,startAvailableKiB=start,minAvailableKiB=low,actualPeakRSSKiB=peak,actualElapsedSec=round(time.monotonic()-t,4),
  exit=q.returncode,guard=stop,diagnostics=diags,parsedAudits=ax,rawSHA256=sha(G),rawBytes=G.stat().st_size,
  strictOriginalSubwindowVerified=ok,verifiedContiguousEnd=current,uniqueAfter=15011+current-19508,
  newUnique=(hi-lo+1) if ok else 0,officialStockVerified=False,resultingArtifacts=[oa] if oa else [])
J.open('x').write(json.dumps(out,indent=2,sort_keys=True)+'\n')
print('ACTUAL',json.dumps(out,sort_keys=True))
print('ACTUAL_SHA256',sha(J))
print('RAW_TAIL',raw[-2500:])
raise SystemExit(0 if ok else 1)
