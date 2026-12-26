"""Exact prepared V38 parts 5–7 only; check action needs an explicit current allocation."""
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import json,re,os,time,psutil,subprocess,signal,shutil
D=Path(__file__).resolve().parent;B=D.parent;R=B.parents[1];C=D/'candidates';F=R/'toolchain/formal-conjectures';T=R/'toolchain/lean-4.33.1-linux/bin';K=F/'.lake/packages'
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h,b=None):
    assert p.is_file() and not p.is_symlink() and H(p)==h and (b is None or p.stat().st_size==b),p
    return p
def j(p,h):return json.loads(pin(p,h).read_bytes())
def mem():return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def active():return any(q.info.get('status')!='zombie' and q.info.get('name') in ('lean','lean4','lake') for q in psutil.process_iter(['name','status']))
ap=ArgumentParser();ap.add_argument('action',choices=('preflight','check'));ap.add_argument('--part',type=int,choices=(5,6,7),required=True)
ap.add_argument('--allocated',type=int,choices=(5,6,7));a=ap.parse_args()
M=pin(C/'CANDIDATE-MANIFEST.json','d9440a247957e36e6a450e7cdb7f5e4156bea08d94b443e561dc5212c5902ed1'); docs=json.loads(M.read_bytes());plan=docs['plans'][a.part-1]
assert plan['part']==a.part and plan['interval']=={5:[21237,21332],6:[21333,21748],7:[21749,22260]}[a.part]
assert plan['imports']==['WiderH2AdaptiveDevCore'] and not plan['hard23869Imported']
assert plan['oldProbeProxy']=={5:4287,6:3369,7:4551}[a.part] and plan['expectedAudit']==f'WiderH2V38Part{a.part:02d}.covered'
primary=pin(D/'PRIMARY-REBLOCK-PLAN.json','351febad5a1ae19b7a08e70611db4fe73b45264bd7df27a56f3b6836f6bc1c13');assert docs['staticPrimarySHA']==H(primary)
assert json.loads(primary.read_bytes())['staticPrimary']['batches'][a.part-1]['routeBytesSHA']==plan['unchangedRouteSHA']
S=pin(C/plan['source'][0],plan['source'][2],plan['source'][1]);text=S.read_text()
assert re.findall(r'^#print axioms (\w+)$',text,re.M)==['covered'] and not re.search(r'^(?!\s*/)[^\n]*\b(sorry|admit|native_decide)\b',text,re.M)
priorSHA='63e8297ca77c2fa9a6f06cbdfcb6fd4f26988ee99c1ed44ffed3863aed58d0e1'; prior=j(D/'H2-STRICT-LEDGER-16740.actual.json',priorSHA)
assert prior['range']==[4501,21236] and prior['total']==16736 and prior['verifiedUniqueCases']==16740 and prior['registeredH2Total']==27004
assert [q['interval'] for q in prior['disjointEvidence']]==[[23869,23869],[29204,29204],[30428,30428],[31310,31310]]
exact_earlier={1:'c64d44ba6154b88b47eef46ebe93f65dfea8675c62602740fa0aefdbb38654a6',
  2:'1deff9b9ac2a1df266c248eb64fb95344ab8cad6c35c0ec7e805c6f6b41b06df',
  3:'3d35dfb259798184215432459d6543737436c40b9800db1a84ee84a58f8b779e',
  4:'8852cc976d6ae3d9d0e47be5980db57770b6f0f44f811a411687bd5723bb75ec'}
assert [e['part'] for e in prior['evidence'][-4:]]==[1,2,3,4]
assert {e['part']:e['originalActualSHA256'] for e in prior['evidence'][-4:]}==exact_earlier
previous=[]; last=20020
for i in range(1,a.part):
    p=docs['plans'][i-1]; st=f'WiderH2V38Part{i:02d}'; rp=C/(st+'.local.actual.json')
    assert rp.is_file() and not rp.is_symlink()
    if i<=4:pin(rp,exact_earlier[i])
    v=json.loads(rp.read_bytes())
    assert v['part']==i and v['range']==p['interval'] and v['strictOriginalSubwindowVerified'] and v['exit']==0 and v['guard'] is None and not v['diagnostics'] and not v['officialStockVerified']
    assert v['source']==p['source'] and v['candidateManifestSHA']==H(M) and v['expectedAudit']==p['expectedAudit']
    assert v['range'][0]==last+1 and v['newComparisonCases']==v['range'][1]-last
    assert set(v['parsedAudits'])=={p['expectedAudit']} and all(set(z)<={'propext','Classical.choice','Quot.sound'} for z in v['parsedAudits'].values())
    if i>1:
        expected_sha='6bd3c2d5a0e52b6d14df8a283decf5e32e8392db2107a5271af1c3a56fba6ea6' if i<=4 else priorSHA
        assert v['priorLedgerSHA']==expected_sha and v['previousV38Evidence']==previous
    sn,sb,sh=v['source'];pin(C/sn,sh,sb)
    on,ob,oh=v['resultingArtifacts'][0];pin(C/on,oh,ob);pin(C/(st+'.local.log'),v['rawSHA256'],v['rawBytes'])
    previous.append([i,H(rp),v['range']]);last=v['range'][1]
assert last+1==plan['interval'][0]
core=B/'h2-local-adaptive-core-v75'; coreSHA='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'; old=j(core/'core.restored.local.actual.json',coreSHA)
assert old['exit']==0 and old['trustedLocalOnly'] and old['reproducedPreviousArtifact'] and old['guard'] is None
assert old['resultingArtifacts']==[['WiderH2AdaptiveDevCore.olean',6028464,'8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8']]
for fn,size,digest in old['resultingArtifacts']:pin(core/fn,digest,size)
def git(p):return subprocess.check_output(['git','-C',str(p),'rev-parse','--verify','HEAD'],text=True,timeout=8).strip()
assert git(F)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and git(K/'mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
env={k:v for k,v in os.environ.items() if k in ('PATH','LANG','LC_ALL','TZ')}
env.update(PATH=str(T)+':'+env.get('PATH','/usr/bin:/bin'),GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',
    LEAN_PATH=':'.join(map(str,[C,core,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())])))
ver=subprocess.check_output([str(T/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert ver=='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
CAP,FLOOR,MIN,TIME=4456448,1572864,6291456,180
start=mem(); idle=not active()
meta=dict(part=a.part,previousV38Evidence=previous,range=plan['interval'],source=plan['source'],candidateManifestSHA=H(M),primaryPlanSHA=H(primary),expectedAudit=plan['expectedAudit'],priorLedgerSHA=priorSHA,
          coreActualSHA=coreSHA,toolchain=ver,oldProbeProxy=plan['oldProbeProxy'],maxRSSKiB=CAP,minAvailableFloorKiB=FLOOR,requiredStartAvailableKiB=MIN,timeoutSec=TIME)
print('V38_567_PREFLIGHT',json.dumps(dict(meta,startAvailableKiB=start,compilerIdle=idle),sort_keys=True),flush=True)
if a.action=='preflight':raise SystemExit(0)
assert a.allocated==a.part and start>=MIN and idle and shutil.disk_usage(C).free>=4*2**30
O=S.with_suffix('.olean');G=C/(S.stem+'.local.log');J=C/(S.stem+'.local.actual.json');assert not any(p.exists() or p.is_symlink() for p in (O,G,J))
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(T/'lean'),'--trust=0','--threads=1','-DwarningAsError=true','-o',O.name,S.name]
t=time.monotonic();peak,low,reason=0,start,None
with G.open('xb') as f:
    proc=subprocess.Popen(cmd,env=env,cwd=C,stdout=f,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,start_new_session=True)
    parent=psutil.Process(proc.pid)
    while proc.poll() is None:
        try:allp=[parent,*parent.children(recursive=True)]
        except psutil.Error:allp=[]
        rss=0
        for q in allp:
            try:rss+=q.memory_info().rss//1024
            except psutil.Error:pass
        peak=max(peak,rss);low=min(low,mem())
        if rss>CAP:reason='rss_cap'
        elif low<FLOOR:reason='available_floor'
        elif time.monotonic()-t>=TIME:reason='outer_deadline'
        if reason:
            try:os.killpg(proc.pid,signal.SIGTERM)
            except ProcessLookupError:pass
            try:proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                try:os.killpg(proc.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                proc.wait(timeout=6)
            break
        time.sleep(.2)
raw=G.read_text(errors='replace'); pattern=re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",re.M)
pairs=pattern.findall(raw);ax={n:[u.strip() for u in p.split(',') if u.strip()] for n,p in pairs}
err=[line for line in raw.splitlines() if re.search(r'\b(error|warning)(?:\([^\r\n)]*\))?:',line,re.I)]
art=[[O.name,O.stat().st_size,H(O)]] if O.is_file() and not O.is_symlink() else []
okay=proc.returncode==0 and reason is None and bool(art) and not err and not pattern.sub('',raw).strip() and len(pairs)==1 and set(ax)=={plan['expectedAudit']} and all(set(p)<={'propext','Classical.choice','Quot.sound'} for p in ax.values())
result=dict(meta,exit=proc.returncode,guard=reason,peakRSSKiB=peak,startAvailableKiB=start,minAvailableKiB=low,wallSec=round(time.monotonic()-t,4),
    rawBytes=G.stat().st_size,rawSHA256=H(G),digestOfGuardScript=H(Path(__file__)),parsedAudits=ax,diagnostics=err,resultingArtifacts=art,
    strictOriginalSubwindowVerified=okay,newComparisonCases=(plan['interval'][1]-plan['interval'][0]+1 if okay else 0),officialStockVerified=False)
J.open('x').write(json.dumps(result,sort_keys=True,indent=2)+'\n')
print('V38_567_ACTUAL_SHA',H(J),flush=True);print('V38_567_ACTUAL',json.dumps(result,sort_keys=True),flush=True)
print(raw[-2500:],flush=True)
raise SystemExit(0 if okay else 1)
