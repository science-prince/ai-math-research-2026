"""Exact prepared V38 parts 9–11 only; check action needs an explicit current allocation."""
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
ap=ArgumentParser();ap.add_argument('action',choices=('preflight','check'));ap.add_argument('--part',type=int,choices=(9,10,11),required=True)
ap.add_argument('--allocated',type=int,choices=(9,10,11));a=ap.parse_args()
M=pin(C/'CANDIDATE-MANIFEST.json','d9440a247957e36e6a450e7cdb7f5e4156bea08d94b443e561dc5212c5902ed1'); docs=json.loads(M.read_bytes());plan=docs['plans'][a.part-1]
assert plan['part']==a.part and plan['interval']=={9:[22773,22868],10:[22869,23028],11:[23029,23060]}[a.part]
assert plan['imports']==['WiderH2AdaptiveDevCore'] and not plan['hard23869Imported']
assert plan['oldProbeProxy']=={9:4332,10:2533,11:4191}[a.part] and plan['expectedAudit']==f'WiderH2V38Part{a.part:02d}.covered'
primary=pin(D/'PRIMARY-REBLOCK-PLAN.json','351febad5a1ae19b7a08e70611db4fe73b45264bd7df27a56f3b6836f6bc1c13');assert docs['staticPrimarySHA']==H(primary)
assert json.loads(primary.read_bytes())['staticPrimary']['batches'][a.part-1]['routeBytesSHA']==plan['unchangedRouteSHA']
S=pin(C/plan['source'][0],plan['source'][2],plan['source'][1]);text=S.read_text()
assert re.findall(r'^#print axioms (\w+)$',text,re.M)==['covered'] and not re.search(r'^(?!\s*/)[^\n]*\b(sorry|admit|native_decide)\b',text,re.M)
P8=D/'part8-split-v1';priorSHA='4001b18f0f86b3d2e92abc46aaa3e02854ae9e9779419efb295a510c4ba85f03';prior=j(P8/'H2-STRICT-LEDGER-18276.actual.json',priorSHA)
assert prior['range']==[4501,22772] and prior['total']==18272 and prior['verifiedUniqueCases']==18276 and prior['registeredH2Total']==27004
assert [q['interval'] for q in prior['disjointEvidence']]==[[23869,23869],[29204,29204],[30428,30428],[31310,31310]]
assert [q['partTag'] for q in prior['evidence'][-2:]]==['A','B']
assert len(prior['reblockJoinedEvidence'])==1 and prior['reblockJoinedEvidence'][0]['count']==0
h0='f4b49c37aa095a79d650822f8e5154eeb18111705cc40406032cdc4be2a2825f'
assert prior['reblockJoinedEvidence'][0]['originalActualSHA256']==h0
j8=j(P8/'WiderH2V38Part08Split.local.actual.json',h0)
assert j8['strictModuleVerified'] and j8['partTag']=='join' and j8['range']==[22261,22772] and j8['exit']==0 and j8['guard'] is None and not j8['diagnostics'] and j8['newComparisonCases']==0
for tag,k,x in zip(('A','B'),prior['evidence'][-2:],j8['previousSplitEvidence']):
    f=P8/f'WiderH2V38Part08{tag}.local.actual.json';y=j(f,k['originalActualSHA256']);assert x==[tag,H(f),y['range']] and y['strictModuleVerified'] and y['exit']==0 and y['guard'] is None and not y['diagnostics']
    n,z,h=y['resultingArtifacts'][0];pin(P8/n,h,z)
    pin(P8/f'WiderH2V38Part08{tag}.local.log',y['rawSHA256'],y['rawBytes'])
    n,z,h=y['source'];pin(P8/n,h,z)
n,z,h=j8['resultingArtifacts'][0];pin(P8/n,h,z)
pin(P8/'WiderH2V38Part08Split.local.log',j8['rawSHA256'],j8['rawBytes'])
previous=[['8join',h0,j8['range']]];last=22772
for i in range(9,a.part):
    p=docs['plans'][i-1];st=f'WiderH2V38Part{i:02d}';rp=C/(st+'.local.actual.json')
    assert rp.is_file() and not rp.is_symlink();v=json.loads(rp.read_bytes())
    assert v['part']==i and v['range']==p['interval'] and v['strictOriginalSubwindowVerified'] and v['exit']==0 and v['guard'] is None and not v['diagnostics'] and not v['officialStockVerified']
    assert v['source']==p['source'] and v['candidateManifestSHA']==H(M) and v['expectedAudit']==p['expectedAudit']
    assert v['range'][0]==last+1 and v['newComparisonCases']==v['range'][1]-last
    assert set(v['parsedAudits'])=={p['expectedAudit']} and all(set(z)<={'propext','Classical.choice','Quot.sound'} for z in v['parsedAudits'].values())
    assert v['priorLedgerSHA']==priorSHA and v['previousV38Evidence']==previous
    sn,sb,sh=v['source'];pin(C/sn,sh,sb);on,ob,oh=v['resultingArtifacts'][0];pin(C/on,oh,ob);pin(C/(st+'.local.log'),v['rawSHA256'],v['rawBytes'])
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
print('V38_911_PREFLIGHT',json.dumps(dict(meta,startAvailableKiB=start,compilerIdle=idle),sort_keys=True),flush=True)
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
print('V38_911_ACTUAL_SHA',H(J),flush=True);print('V38_911_ACTUAL',json.dumps(result,sort_keys=True),flush=True)
print(raw[-2500:],flush=True)
raise SystemExit(0 if okay else 1)
