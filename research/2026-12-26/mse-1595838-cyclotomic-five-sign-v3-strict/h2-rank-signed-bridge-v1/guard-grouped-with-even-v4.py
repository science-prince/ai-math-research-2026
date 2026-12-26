"""Private Lean probe: one approved draft module only, no proof or official claims on failure."""
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import json,os,psutil,re,shutil,signal,subprocess,time
D=Path(__file__).resolve().parent;P=D.parent;R=P.parents[1]
T=R/'toolchain/lean-4.33.1-linux/bin';F=R/'toolchain/formal-conjectures';K=F/'.lake/packages'
C=P/'h2-local-adaptive-core-v75';W=P/'h2-rank-wheel-min-product-lean-v1'
Q=(
 ('WiderLeastRankBudgetV2Draft','26d7b6da2e7a4f264e7cf0599c87c89cefbc1d991e80a297aaaa093ef60c82de',()),
 ('WiderGroupEulerV1Draft','d1f1bcb3539547689d72b00a05017426a9fe0f680c4f0aece09560ac91e78988',(1,)),
 ('WiderFibNeighborByEulerV2Draft','ac5a677840beb4853a25b1b009fa5caaa7db2d233d8c600aceaacdc7e8d3bc63',()),
 ('WiderFibUnsignedLeastRankV1Draft','135b0071a3f9caa8663e48cb5ea581d760db296bbd0d1860f27463fb118bd822',(1,2,3)),
 ('WiderFibEvenRankScalarV1Draft','8f3e4dd7472b24c22c02b30a35f7d83f7fbb282f064483f56e943a52e45bc0d8',()),
 ('WiderFibEvenRankCongruenceV1Draft','2e1f8a4ca2d87014ca21070a52b289282eb0b6728041ef267f2a3986236e5547',(5,)),
 ('WiderFibEvenRankScalarV2Draft','4021830f05a07cdd7642a1db2d67bf48ec3b2c03d502e70eb144f840a4190cc8',()),
 ('WiderFibEvenRankCongruenceV2Draft','1478732b5be99efb874dc73da78c2e4dbc967dc8b1a69a77bb3bbfe097fb9617',(7,)),
 ('WiderFibNeighborByEulerV4Draft','e1a506a1c57ccc0a021e7c10b7bf1f61154c3c8fd05ada47ddd3084041934a3a',()),
 ('WiderFibFiveCyclotomicV2Draft','57ee467f550c725c411d0d3d7ebb0cae1ff4f21ca651e15bb99ef788c1e5ab2b',()),
 ('WiderFibFiveCyclotomicV3Draft','d61bc175a1b245b8cf2c257e9e583befd7011075797f1323f6d565268527fff0',()))
A=ArgumentParser();A.add_argument('action',choices=('preflight','check'))
A.add_argument('--module',type=int,choices=range(1,12),required=True)
A.add_argument('--allocated',type=int,choices=range(1,12))
a=A.parse_args()
def sh(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):
    assert p.is_file() and not p.is_symlink() and sh(p)==h,p
    return p
def mem():
    return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def active():
    return any(x.info.get('status')!='zombie' and x.info.get('name') in ('lean','lean4','lake')
        for x in psutil.process_iter(['name','status']))
AL={'propext','Classical.choice','Quot.sound'}
cc=pin(C/'core.restored.local.actual.json','799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f')
wc=pin(W/'generic-v1.local.actual.json','8b4892669b2a2ab1bfe8dce005686ccadbe23b66cb37ac410858f586b500af65')
for dx,c in [(C,cc),(W,wc)]:
    z=json.loads(c.read_bytes())
    assert z['exit']==0 and z['guard'] is None and not z['diagnostics']
    assert all(set(v)<=AL for v in z['parsedAudits'].values()) and z['parsedAudits']
    for n,b,h in z['resultingArtifacts']:
        p=pin(dx/n,h);assert p.stat().st_size==b
name,h,deps=Q[a.module-1]
checks={}
for i in deps:
    nn,hh,_=Q[i-1];r=D/(nn+'.local.actual.json')
    z=json.loads(r.read_bytes())
    assert z['strictGenericDraftVerified'] and z['exit']==0 and z['guard'] is None and not z['diagnostics'] and not z['officialStockVerified']
    assert z['source'][2]==hh and z['module']==i and z['pinnedCoreActualSHA']==sh(cc) and z['pinnedWheelActualSHA']==sh(wc)
    for n,b,c in z['resultingArtifacts']:
        p=pin(D/n,c);assert p.stat().st_size==b
    pin(D/(nn+'.local.log'),z['rawSHA256'])
    checks[i]=sh(r)
S=pin(D/(name+'.lean'),h);O=S.with_suffix('.olean')
js=D/(name+'.local.actual.json');lg=D/(name+'.local.log')
assert not re.search(r'^(?!\s*/)[^\n]*\b(sorry|admit|native_decide)\b',S.read_text(),re.M)
names={name+'.'+n for n in re.findall(r'^#print axioms (\w+)$',S.read_text(),re.M)}
assert names
def git(p):return subprocess.check_output(['git','-C',str(p),'rev-parse','--verify','HEAD'],text=True,timeout=8).strip()
assert git(F)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and git(K/'mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
venv={k:os.environ[k] for k in ('PATH','LANG','LC_ALL','TZ') if k in os.environ}
venv.update(PATH=str(T)+':'+venv.get('PATH','/usr/bin:/bin'),GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',
    LEAN_PATH=':'.join(map(str,[D,C,W,F/'.lake/build/lib/lean',*sorted(q for q in K.glob('*/.lake/build/lib/lean') if q.is_dir())])))
ver=subprocess.check_output([str(T/'lean'),'--version'],env=venv,text=True,timeout=8).strip()
assert ver.startswith('Lean (version 4.33.1,') and '819816b2' in ver
cap,floor,startmin,limit=4456448,1572864,6291456,90
start=mem()
print('GROUP_PREFLIGHT',json.dumps(dict(module=a.module,names=sorted(names),deps=checks,availableKiB=start,
                            noCompiler=not active(),sourceSHA=h,guard=[cap,floor,startmin,limit])),flush=True)
if a.action=='preflight':raise SystemExit(0)
assert a.allocated==a.module and start>=startmin and not active() and shutil.disk_usage(D).free>=4*2**30
assert not any(n.exists() or n.is_symlink() for n in (js,lg,O))
t=time.monotonic();low=start;peak=0;stop=None
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',
 str(T/'lean'),'--trust=0','--threads=1','-DwarningAsError=true','-o',O.name,S.name]
with lg.open('xb') as f:
    p=subprocess.Popen(cmd,env=venv,cwd=D,stdout=f,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,start_new_session=True)
    cur=psutil.Process(p.pid)
    while p.poll() is None:
        try:q=[cur,*cur.children(recursive=True)]
        except psutil.Error:q=[]
        rss=0
        for v in q:
            try:rss+=v.memory_info().rss//1024
            except psutil.Error:pass
        peak=max(peak,rss);low=min(low,mem())
        if rss>cap:stop='rss_cap'
        elif low<floor:stop='available_floor'
        elif time.monotonic()-t>=limit:stop='outer_deadline'
        if stop:
            try:os.killpg(p.pid,signal.SIGTERM)
            except ProcessLookupError:pass
            try:p.wait(timeout=2)
            except subprocess.TimeoutExpired:
                try:os.killpg(p.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                p.wait(timeout=6)
            break
        time.sleep(.2)
raw=lg.read_text(errors='replace')
pairs=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",raw,re.M)
ax={n:[v.strip() for v in x.split(',') if v.strip()] for n,x in pairs}
diags=[l for l in raw.splitlines() if re.search(r'\b(error|warning)(?:\([^\r\n)]*\))?:',l,re.I)]
art=[[O.name,O.stat().st_size,sh(O)]] if O.is_file() and not O.is_symlink() else []
ok=p.returncode==0 and stop is None and bool(art) and not diags and len(pairs)==len(names) and set(ax)==names and all(set(z)<=AL for z in ax.values())
v=dict(module=a.module,source=[S.name,S.stat().st_size,sh(S)],toolchain=ver,pinnedPrerequisiteReceipts=checks,
       pinnedCoreActualSHA=sh(cc),pinnedWheelActualSHA=sh(wc),resultingArtifacts=art,exit=p.returncode,guard=stop,
       diagnostics=diags,parsedAudits=ax,rawSHA256=sh(lg),rawBytes=lg.stat().st_size,startAvailableKiB=start,
       minAvailableKiB=low,peakRSSKiB=peak,wallSec=round(time.monotonic()-t,4),
       strictGenericDraftVerified=ok,newComparisonCases=0,officialStockVerified=False)
js.open('x').write(json.dumps(v,sort_keys=True,indent=2)+'\n')
print('GROUP_ACTUAL_SHA',sh(js),flush=True);print('GROUP_ACTUAL',json.dumps(v,sort_keys=True),flush=True)
print(raw[-3000:],flush=True)
raise SystemExit(0 if ok else 1)
