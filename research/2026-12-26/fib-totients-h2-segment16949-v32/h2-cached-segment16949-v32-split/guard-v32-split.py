"""One V32 subwindow at a time. Freeze and check exact preceding receipts first."""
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
L0='79bf6f88dbae537681a1bfbc1b5feb2c63491d3a069cd6989b890453cf0b6bb7'
V31='302b2e24fae56beade844cd0f11f9a713f1bacb13f92a2315d925f683494b4d3'
N18='f7003970b9f6cc0cb36af929efb6c38b0d321f6d13080431845c7b567b39034a'
A='58c5d5eab3252ebd17d40e3fb117851ca11bf61d888d92a3308ac5fa19afea5a'
PACK='d0157e3653f97d334ed69cfcf2b26d79e00f0c00d163575c2ead7ef7165b735f'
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
    for p in psutil.process_iter(['name','memory_info']):
        try:
            n=p.info['name'] or ''
            mi=p.info['memory_info']
            if n.startswith(('lean','lake')) and mi and mi.rss>500000*1024:return True
        except psutil.Error:pass
    return False
def physical(path,receipt):
    name,size,h=receipt
    p=pin(path/name,h)
    assert p.stat().st_size==size
    return p
a=argparse.ArgumentParser()
a.add_argument('action',choices=('preflight','verify'))
a.add_argument('--part',type=int,required=True,choices=(1,2,3))
a.add_argument('--allocated',type=int,choices=(1,2,3))
args=a.parse_args()
z=j(D/'v32-split.static.json',PACK)
assert z['pinnedCoverageLedgerSHA']==L0 and z['originalArithmeticSHA']==A and z['comparisonCount']==512
assert [sorted(v['period']) for v in z['parts']]==[[16949,17172],[17173,17204],[17205,17460]]
assert [sum(v['probeCounts']) for v in z['parts']]==[1888,5138,3487]
old=j(P/'h2-verified-prefix-ledger-12448-with-18151.actual.json',L0)
assert old['range']==[4501,16948] and old['total']==12448 and old['verifiedUniqueCases']==12450
assert sorted(r['interval'][0] for r in old['disjointEvidence'])==[18151,29204]
v31=j(P/'h2-cached-segments-v79/eighteenth-restored.local.actual.json',V31)
assert v31['caseWindow']==[16437,16948] and v31['trustedLocalOnly'] and v31['exit']==0 and v31['guard'] is None
oldProof=physical(P/'h2-cached-segments-v79',v31['resultingArtifacts'][0])
extraDir=P/'h2-rank-wheel-min-product-lean-v1'
n18=j(extraDir/'n18151-v5.local.actual.json',N18)
assert n18['strictNewOriginalComparisonVerified'] and n18['exit']==0 and n18['guard'] is None and n18['verifiedUniqueAfter']==12450
extra=physical(extraDir,n18['resultingArtifacts'][0])
cc=j(C/'core.restored.local.actual.json',CORE)
assert cc['exit']==0 and cc['trustedLocalOnly'] and cc['reproducedPreviousArtifact'] and cc['guard'] is None and cc['resultingArtifacts']==[[CB.name,6028464,CS]]
pin(CB,CS)
arith=j(D/'whole-range-independent.raw.json',A)
assert arith['priorLedgerSHA256']==z['arithmeticLedgerSHA'] and arith['range']==[16949,17460] and arith['residualCoprimeProbes']==10513
assert arith['sourceSHA256']==z['originalSource'][2] and arith['words']==16
pin(P/'h2-cached-segments-v79'/z['originalSource'][0],z['originalSource'][2])
w=z['parts'][args.part-1]
lo,hi=w['period']
S=physical(D,w['source'])
scopeAudit=w['expectedAudit']
allowed={'propext','Classical.choice','Quot.sound'}
earlier=[]
end=16948
for i in range(1,args.part):
    p=D/f'part{i}.local.actual.json'
    q=json.loads(p.read_bytes())
    expected=z['parts'][i-1]
    assert q['strictOriginalSubwindowVerified'] and q['part']==i and q['exit']==0 and q['guard'] is None and not q['diagnostics']
    assert q['source']==expected['source'] and q['range']==expected['period'] and q['splitManifestSHA']==PACK and q['priorCoverageLedgerSHA']==L0
    assert q['parsedAudits'].keys()=={expected['expectedAudit']} and set(next(iter(q['parsedAudits'].values())))<=allowed
    assert q['range'][0]==end+1 and q['uniqueAfter']==12450+q['range'][1]-16948
    end=q['range'][1]
    physical(D,q['resultingArtifacts'][0]);pin(D/f'part{i}.local.log',q['rawSHA256'])
    earlier.append([i,sha(p),q['range']])
assert end+1==lo
paths=[D,C,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())]
env=dict(os.environ,PATH=str(T)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,paths)),GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
ver=subprocess.check_output([str(T/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert ver.startswith('Lean (version 4.33.1,') and '819816b2' in ver
cap,floor,ready,limit=4456448,1572864,6291456,180
base=dict(scope='One strict exact V32 subwindow, no official H2 verdict.',part=args.part,source=w['source'],range=w['period'],
          probes=sum(w['probeCounts']),expectedAudit=scopeAudit,splitManifestSHA=PACK,priorCoverageLedgerSHA=L0,
          pinnedCoreActualSHA=CORE,pinnedN18151ActualSHA=N18,previousSubwindowEvidence=earlier,toolchain=ver,
          capKiB=cap,floorKiB=floor,requiredStartKiB=ready,deadlineSec=limit)
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem(),existingCompiler=competing()),sort_keys=True),flush=True)
if args.action=='preflight':raise SystemExit(0)
assert args.allocated==args.part
J=D/f'part{args.part}.local.actual.json'
G=D/f'part{args.part}.local.log'
O=D/(S.stem+'.olean')
assert not any(p.exists() or p.is_symlink() for p in (J,G,O))
start=mem();assert start>=ready and not competing() and shutil.disk_usage(D).free>=4*2**30
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(T/'lean'),'--trust=0','--threads=1','-o',O.name,S.name]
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
  strictOriginalSubwindowVerified=ok,verifiedContiguousEnd=current,uniqueAfter=12450+current-16948,
  newUnique=(hi-lo+1) if ok else 0,officialStockVerified=False,resultingArtifacts=[oa] if oa else [])
J.open('x').write(json.dumps(out,indent=2,sort_keys=True)+'\n')
print('ACTUAL',json.dumps(out,sort_keys=True))
print('ACTUAL_SHA256',sha(J))
print('RAW_TAIL',raw[-2500:])
raise SystemExit(0 if ok else 1)
