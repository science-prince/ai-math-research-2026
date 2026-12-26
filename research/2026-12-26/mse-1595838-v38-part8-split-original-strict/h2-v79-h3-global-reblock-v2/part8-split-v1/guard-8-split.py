"""Exact V38 split8 A/B/join only; check action needs an explicit current allocation."""
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import json,re,os,time,psutil,subprocess,signal,shutil
D=Path(__file__).resolve().parent;P=D.parent;B=P.parent;R=B.parents[1];C=D;F=R/'toolchain/formal-conjectures';T=R/'toolchain/lean-4.33.1-linux/bin';K=F/'.lake/packages'
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h,b=None):
    assert p.is_file() and not p.is_symlink() and H(p)==h and (b is None or p.stat().st_size==b),p
    return p
def j(p,h):return json.loads(pin(p,h).read_bytes())
def mem():return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def active():return any(q.info.get('status')!='zombie' and q.info.get('name') in ('lean','lean4','lake') for q in psutil.process_iter(['name','status']))
ap=ArgumentParser();ap.add_argument('action',choices=('preflight','check'));ap.add_argument('--part',choices=('A','B','join'),required=True)
ap.add_argument('--allocated',choices=('A','B','join'));a=ap.parse_args()
M=pin(D/'STATIC-MANIFEST.json','088e2b24a384e9e67a374bfbdbcae1d2ddfea11474dadbcf9c894877d3cb5888');md=json.loads(M.read_bytes())
raw=md['parts'];join=md['join'];TAGS=['A','B','join'];planBy=dict(zip(TAGS,[*raw,join])); plan=planBy[a.part]
assert md['originalRange']==[22261,22772] and [q['scope'] for q in raw]==[[22261,22580],[22581,22772]] and [q['proxy'] for q in raw]==[853,4274]
assert len(raw)==2 and join['requiresBothPreviousStrictSuccessful']
origin=P/'candidates'/md['originalHypothesisSource'][0];pin(origin,md['originalHypothesisSource'][2],md['originalHypothesisSource'][1])
priorSHA=md['previousLedgerSHA'];assert priorSHA=='b9e3909213b002b38f210f1d599b1adb6e5c5f763cff54be5451c9120425741c'
prior=j(P/'H2-STRICT-LEDGER-17764.actual.json',priorSHA)
assert prior['range']==[4501,22260] and prior['total']==17760 and prior['verifiedUniqueCases']==17764 and prior['registeredH2Total']==27004
assert [q['interval'] for q in prior['disjointEvidence']]==[[23869,23869],[29204,29204],[30428,30428],[31310,31310]]
for number,entry in zip((5,6,7),prior['evidence'][-3:]):
    p2=P/'candidates'; name=f'WiderH2V38Part{number:02d}'
    r0=j(p2/(name+'.local.actual.json'),entry['originalActualSHA256'])
    assert r0['range']==entry['interval'] and r0['part']==number and r0['strictOriginalSubwindowVerified'] and r0['exit']==0 and r0['guard'] is None and not r0['diagnostics']
    fn,sz,h=r0['resultingArtifacts'][0];pin(p2/fn,h,sz)
    pin(p2/(name+'.local.log'),r0['rawSHA256'],r0['rawBytes'])
previous=[]
for previousTag in TAGS[:TAGS.index(a.part)]:
    q=planBy[previousTag];p0=D/(Path(q['source'][0]).stem+'.local.actual.json')
    assert p0.is_file() and not p0.is_symlink(); v=json.loads(p0.read_bytes())
    assert v['partTag']==previousTag and v['range']==q['scope'] and v['strictModuleVerified'] and v['exit']==0 and v['guard'] is None and not v['diagnostics']
    assert v['candidateSplitSHA']==H(M) and v['previousSplitEvidence']==previous and v['source']==q['source'] and v['priorLedgerSHA']==priorSHA
    assert v['newComparisonCases']==q['scope'][1]-q['scope'][0]+1 and set(v['parsedAudits'])=={q['expectedAudit']}
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in v['parsedAudits'].values())
    fn,sz,h=v['resultingArtifacts'][0];pin(D/fn,h,sz)
    pin(D/(Path(q['source'][0]).stem+'.local.log'),v['rawSHA256'],v['rawBytes']);previous.append([previousTag,H(p0),v['range']])
S=pin(D/plan['source'][0],plan['source'][2],plan['source'][1]);text=S.read_text()
assert re.findall(r'^#print axioms (\w+)$',text,re.M)==['covered'] and not re.search(r'^(?!\s*/)[^\n]*\b(sorry|admit|native_decide)\b',text,re.M)
interval=md['originalRange'] if a.part=='join' else plan['scope']; contribution=0 if a.part=='join' else interval[1]-interval[0]+1
core=B/'h2-local-adaptive-core-v75'; coreSHA='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'; old=j(core/'core.restored.local.actual.json',coreSHA)
assert old['exit']==0 and old['trustedLocalOnly'] and old['reproducedPreviousArtifact'] and old['guard'] is None
assert old['resultingArtifacts']==[['WiderH2AdaptiveDevCore.olean',6028464,'8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8']]
for fn,sz,h in old['resultingArtifacts']:pin(core/fn,h,sz)
def git(p):return subprocess.check_output(['git','-C',str(p),'rev-parse','--verify','HEAD'],text=True,timeout=8).strip()
assert git(F)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and git(K/'mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
env={k:v for k,v in os.environ.items() if k in ('PATH','LANG','LC_ALL','TZ')}
env.update(PATH=str(T)+':'+env.get('PATH','/usr/bin:/bin'),GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',
    LEAN_PATH=':'.join(map(str,[C,core,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())])))
ver=subprocess.check_output([str(T/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert ver=='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
CAP,FLOOR,MIN,TIME=4456448,1572864,6291456,180
start=mem(); idle=not active()
meta=dict(partTag=a.part,range=interval,source=plan['source'],candidateSplitSHA=H(M),expectedAudit=plan['expectedAudit'],priorLedgerSHA=priorSHA,
          previousSplitEvidence=previous,coreActualSHA=coreSHA,toolchain=ver,oldProbeProxy=plan.get('proxy',0),maxRSSKiB=CAP,
          minAvailableFloorKiB=FLOOR,requiredStartAvailableKiB=MIN,timeoutSec=TIME)
print('V38_SPLIT08_PREFLIGHT',json.dumps(dict(meta,startAvailableKiB=start,compilerIdle=idle),sort_keys=True),flush=True)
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
    strictModuleVerified=okay,newComparisonCases=(contribution if okay else 0),officialStockVerified=False)
J.open('x').write(json.dumps(result,sort_keys=True,indent=2)+'\n')
print('V38_SPLIT08_ACTUAL_SHA',H(J),flush=True);print('V38_SPLIT08_ACTUAL',json.dumps(result,sort_keys=True),flush=True)
print(raw[-2500:],flush=True)
raise SystemExit(0 if okay else 1)
