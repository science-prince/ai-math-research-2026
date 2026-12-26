"""Run one explicitly handed-off local rank-cache proof or one comparable pilot."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,resource,shutil,signal,subprocess,time
D=Path(__file__).resolve().parent
B=D.parent
T=B.parents[1]/'toolchain'
F=T/'formal-conjectures'; K=F/'.lake/packages'; BIN=T/'lean-4.33.1-linux/bin'
C=B/'h2-local-adaptive-core-v75'
ROLES={'generic':('WiderH2RankWindowCacheV2','f64530b477623d18b124710a47d98116f87ea535fb08a42cb703bc7c09670412',
                   ['support_rankPairs','support_active','get_active_prepare','cached_sound']),
       'old':('WiderH2RankABOriginalV1','b8c700d58521c53fcc71571a3c6201b395ef333a3c3ca3ced26032c7b28e7904',
                   ['exact13365','exact18997','exact15029']),
       'shared':('WiderH2RankABSharedV1','2b1a63bc13bb9822f805681187df2a13f8c75d98dc8afb355676c91b951572ef',
                   ['exact13365','exact18997','exact15029'])}
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h=None):
    assert p.is_file() and not p.is_symlink() and (h is None or H(p)==h),p
    return p
def mem():
    return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def idle():
    return not any(q.info.get('status')!='zombie' and q.info.get('name') in ('lean','lean4','lake') for q in psutil.process_iter(['name','status']))
a=argparse.ArgumentParser()
a.add_argument('action',choices=('preflight','check'))
a.add_argument('role',choices=tuple(ROLES))
a.add_argument('--allocated',choices=tuple(ROLES))
x=a.parse_args()
z,names=x.role,ROLES[x.role][2]
name,ps,_=ROLES[z]
S=pin(D/(name+'.lean'),ps)
ST=pin(D/'RANK-WINDOW-STAGE.static.json','eb08f0e39d93a134c1af404d451fc908fd64e068b2f456798b2c5306dbb7131d')
d=json.loads(ST.read_bytes())
assert d['selectedAB']==[13365,18997,15029] and d['allOldSupportIdentical'] and d['oldRankTestsProxy']==2009616 and d['sharedRankTestsProxy']==390000
for fn,h,ns in ROLES.values():
    y=pin(D/(fn+'.lean'),h).read_text()
    assert re.findall(r'^#print axioms (\S+)$',y,re.M)==[fn+'.'+n for n in ns]
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe)\b',y)
a0=pin(C/'core.restored.local.actual.json','799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f')
c=json.loads(a0.read_bytes())
assert c['exit']==0 and not c['guard'] and c['reproducedPreviousArtifact'] and c['trustedLocalOnly'] and not c['diagnostics']
for n,b,h in (c['source'],c['resultingArtifacts'][0]):
    p=pin(C/n,h);assert p.stat().st_size==b
pin(C/'core.restored.local.log',c['rawSHA256'])
dep=None
if z=='shared' and x.action=='check':
    prior,hh,_=ROLES['generic']
    Jp=pin(D/(prior+'.local.actual.json'))
    j=json.loads(Jp.read_bytes())
    assert j['role']=='generic' and j['strictOk'] and j['exit']==0 and not j['guard'] and j['sourceSHA256']==hh and j['staticSHA256']==H(ST)
    ap=pin(D/(prior+'.olean'),j['oleanSHA256']); assert ap.stat().st_size==j['oleanBytes']
    pin(D/(prior+'.local.log'),j['rawSHA256'])
    dep=H(Jp)
def git(p):
    return subprocess.check_output(['git','-C',str(p),'rev-parse','--verify','HEAD'],text=True,timeout=8).strip()
assert git(F)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and git(K/'mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
env={k:v for k,v in os.environ.items() if k in ('PATH','LANG','LC_ALL','TZ')}
env.update(PATH=str(BIN)+':'+env.get('PATH','/usr/bin:/bin'),GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',
    LEAN_PATH=':'.join(map(str,[D,C,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())])))
ver=subprocess.check_output([str(BIN/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert ver=='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
CAP,FLOOR,MIN,TIME=4456448,1572864,6291456,90
start=mem(); clear=idle()
meta=dict(role=z,sourceSHA256=ps,sourceBytes=S.stat().st_size,staticSHA256=H(ST),toolchain=ver,
    comparisonSamples=d['selectedAB'] if z!='generic' else [],
    caseCredit=0,officialStockVerified=False,priorModuleReceipt=dep,
    startAvailableKiB=start,compilerIdle=clear,capKiB=CAP,minFloorKiB=FLOOR,deadlineSec=TIME)
print('RANK_A_B_PREFLIGHT',json.dumps(meta,sort_keys=True),flush=True)
if x.action=='preflight':raise SystemExit(0)
assert x.allocated==z and start>=MIN and clear and shutil.disk_usage(D).free>=4*2**30
O=S.with_suffix('.olean'); L=D/(name+'.local.log'); J=D/(name+'.local.actual.json')
assert not any(p.exists() or p.is_symlink() for p in (O,L,J))
args=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',
      str(BIN/'lean'),'--trust=0','--threads=1','-DwarningAsError=true','-o',O.name,S.name]
t=time.monotonic(); ru=resource.getrusage(resource.RUSAGE_CHILDREN)
peak,low,reason=0,start,None
with L.open('xb') as f:
    p=subprocess.Popen(args,cwd=D,env=env,stdout=f,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,start_new_session=True)
    parent=psutil.Process(p.pid)
    while p.poll() is None:
        try:live=[parent,*parent.children(recursive=True)]
        except psutil.Error:live=[]
        rss=0
        for w in live:
            try:rss+=w.memory_info().rss//1024
            except psutil.Error:pass
        peak=max(peak,rss);low=min(low,mem())
        if rss>CAP:reason='rss_cap'
        elif low<FLOOR:reason='available_floor'
        elif time.monotonic()-t>=TIME:reason='outer_deadline'
        if reason:
            try:os.killpg(p.pid,signal.SIGTERM)
            except ProcessLookupError:pass
            try:p.wait(timeout=2)
            except subprocess.TimeoutExpired:
                try:os.killpg(p.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                p.wait(timeout=6)
            break
        time.sleep(.15)
rr=resource.getrusage(resource.RUSAGE_CHILDREN)
raw=L.read_text(errors='replace')
pat=re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",re.M)
pairs=pat.findall(raw)
ax={n:[p.strip() for p in v.split(',') if p.strip()] for n,v in pairs}
allowed={'propext','Classical.choice','Quot.sound'}
err=pat.sub('',raw).strip()
passed=(p.returncode==0 and not reason and O.is_file() and not O.is_symlink() and H(S)==ps
    and not err and len(pairs)==len(names) and set(ax)=={name+'.'+n for n in names}
    and all(set(a)<=allowed for a in ax.values()))
res=dict(meta,exit=p.returncode,guard=reason,strictOk=passed,wallSec=round(time.monotonic()-t,4),
         cpuUserSec=round(rr.ru_utime-ru.ru_utime,4),cpuSystemSec=round(rr.ru_stime-ru.ru_stime,4),
         peakRSSKiB=peak,linuxRusageMaxRSSKiB=rr.ru_maxrss,minAvailableKiB=low,
         axes=ax,nonAuditLogTail=err[-6000:],rawSHA256=H(L),rawBytes=L.stat().st_size,guardSHA256=H(Path(__file__)),
         oleanBytes=O.stat().st_size if O.is_file() else None,oleanSHA256=H(O) if O.is_file() else None)
J.open('x').write(json.dumps(res,indent=2,sort_keys=True)+'\n')
print('RANK_A_B_ACTUAL_SHA',H(J),flush=True)
print('RANK_A_B_ACTUAL',json.dumps(res,sort_keys=True),flush=True)
raise SystemExit(0 if passed else 1)
