"""One explicitly assigned module at a time. Preflight never invokes a compiler job."""
from pathlib import Path
from hashlib import sha256
from argparse import ArgumentParser
import re,json,os,psutil,shutil,signal,subprocess,time
D=Path(__file__).resolve().parent; B=D.parent; R=B.parents[1]
T=R/'toolchain/lean-4.33.1-linux/bin'; F=R/'toolchain/formal-conjectures'; K=F/'.lake/packages'
C=B/'h2-local-adaptive-core-v75'; W=B/'h2-rank-wheel-min-product-lean-v1'; M1=B/'h2-n23869-global-unsigned-v1'
AL={'propext','Classical.choice','Quot.sound'}
def sh(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):
    assert p.is_file() and not p.is_symlink() and sh(p)==h,p
    return p
def mem():
    return int(next(z for z in Path('/proc/meminfo').read_text().splitlines() if z.startswith('MemAvailable:')).split()[1])
def active():
    return any(k.info.get('status')!='zombie' and k.info.get('name') in ('lean','lean4','lake')
        for k in psutil.process_iter(['name','status']))
caps=[4456448,1572864,6291456,150]
pins=pin(D/'PINNED-FINAL-V9.json','b0d94d209edeb5f4b24494872dd347e7256ef6259221bc788b8d475df1c7e210')
tb=json.loads(pins.read_bytes()); assert len(tb)==1
parser=ArgumentParser();parser.add_argument('action',choices=('preflight','check'));parser.add_argument('--module',choices=tuple(tb),required=True);parser.add_argument('--allocated',choices=tuple(tb))
a=parser.parse_args(); name=a.module
def checked_artifacts(p,z):
    for n,b,h in z['resultingArtifacts']:
        n0=pin(p/n,h)
        assert n0.stat().st_size==b
for d,n,h in ((C,'core.restored.local.actual.json','799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'),
              (W,'generic-v1.local.actual.json','8b4892669b2a2ab1bfe8dce005686ccadbe23b66cb37ac410858f586b500af65')):
    p=pin(d/n,h);z=json.loads(p.read_bytes())
    assert z['exit']==0 and z['guard'] is None and not z['diagnostics']
    assert all(set(v)<=AL for v in z['parsedAudits'].values()) and z['parsedAudits']
    checked_artifacts(d,z)
def pure_module(p,mod):
    o=p.read_text()
    assert not re.search(r'^(?!\s*/)[^\n]*\b(sorry|admit|native_decide)\b',o,re.M)
    return {mod+'.'+n for n in re.findall(r'^#print axioms (\w+)$',o,re.M)}
prior='WiderGlobalUnsignedRankGateV1'
orig=pin(M1/(prior+'.local.actual.json'),'e78ee8055428f3ed7badfcababc4439a0baa36450520099dbfdba6f39dd2658e')
z=json.loads(orig.read_bytes())
assert z['strictGenericDraftVerified'] and z['exit']==0 and z['guard'] is None and not z['diagnostics']
assert not z['officialStockVerified'] and not z['newComparisonCases']
assert z['source'][2]=='a3ab35a974033ac39998ac09fe1026d405b2fcc91365bcb2b099a94c130a220f'
checked_artifacts(M1,z);pin(M1/(prior+'.local.log'),z['rawSHA256'])
DV3=B/'h2-n23869-stripped-raw-ap-v3'
a3='WiderStrippedRawAPGateV3'
r3=pin(DV3/(a3+'.local.actual.json'),'a328e6cf8eda0d8bffc1a49e561d59d2f89a0eef9770c1bc498508c180782412')
v3=json.loads(r3.read_bytes())
assert v3['strictVerified'] and v3['exit']==0 and v3['guard'] is None and not v3['diagnostics']
assert set(v3['verifiedPrerequisites'])=={prior} and v3['verifiedPrerequisites'][prior]==sh(orig)
assert set(v3['parsedAudits'])==pure_module(DV3/(a3+'.lean'),a3)
assert all(set(z)<=AL for z in v3['parsedAudits'].values())
pin(DV3/(a3+'.lean'),'f1c54b10a28058b04e4f633c32df0eb73bf249202bbf27e0a2e5457d0582e9db')
checked_artifacts(DV3,v3);pin(DV3/(a3+'.local.log'),v3['rawSHA256'])
deps={prior:sh(orig),a3:sh(r3),'WiderRankWheelProductV1':'8b4892669b2a2ab1bfe8dce005686ccadbe23b66cb37ac410858f586b500af65'}
def check_source(n):
    return pin(D/(n+'.lean'),tb[n]['sha256'])
ext4=B/'h2-n23869-optimized-raw-v4'
extR=B/'h2-n23869-linear-tail-v3'
ext4p=pin(ext4/'PINNED-MODULES-V4.json','4c0cd16cfa6d809cde97eb7f4b673fd692a9c3c584a60062b2bdc65c792f4f38')
extRp=pin(extR/'PINNED-ROUNDED-V3.json','b09a9ccb12a096dd3752867a71b3b669ae1190056fb2d4fc3867207ef6adf671')
tb4=json.loads(ext4p.read_bytes());tbR=json.loads(extRp.read_bytes())
def check_prereq(n,trail):
    if n in deps:return
    assert n not in trail and (n in tb4 or n in tbR)
    db,dd,pin0=(tbR,extR,extRp) if n in tbR else (tb4,ext4,ext4p)
    for nn in db[n]['imports']:check_prereq(nn,trail|{n})
    ss=pin(dd/(n+'.lean'),db[n]['sha256']); wanted=pure_module(ss,n)
    p=dd/(n+'.local.actual.json');z=json.loads(p.read_bytes())
    assert p.is_file() and not p.is_symlink() and ss.stat().st_size==db[n]['bytes']
    assert z['strictVerified'] and z['exit']==0 and z['guard'] is None and not z['diagnostics'] and not z['officialStockVerified']
    assert z['module']==n and z['source'][2]==sh(ss) and z['pinsSHA']==sh(pin0)
    assert set(z['parsedAudits'])==wanted and all(set(x)<=AL for x in z['parsedAudits'].values())
    assert all(deps.get(k)==v for k,v in z['verifiedPrerequisites'].items())
    checked_artifacts(dd,z);pin(dd/(n+'.local.log'),z['rawSHA256'])
    deps[n]=sh(p)
for p in tb[name]['imports']:check_prereq(p,{name})
s=check_source(name); wanted=pure_module(s,name);assert wanted and len(wanted)<=32
def git(p):return subprocess.check_output(['git','-C',str(p),'rev-parse','--verify','HEAD'],text=True,timeout=8).strip()
assert git(F)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and git(K/'mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
env={k:os.environ[k] for k in ('PATH','LANG','LC_ALL','TZ') if k in os.environ}
env.update(PATH=str(T)+':'+env.get('PATH','/usr/bin:/bin'),GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',
    LEAN_PATH=':'.join(map(str,[D,ext4,extR,DV3,M1,C,W,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())])))
ver=subprocess.check_output([str(T/'lean'),'--version'],env=env,text=True,timeout=8).strip();assert ver.startswith('Lean (version 4.33.1,') and '819816b2' in ver
out=s.with_suffix('.olean'); js=D/(s.stem+'.local.actual.json'); log=D/(s.stem+'.local.log')
top,floor,startmin,lim=caps
start=mem(); avail=not active()
print('FINAL_V9_PREFLIGHT',json.dumps(dict(module=name,audits=sorted(wanted),sourceSHA256=sh(s),availableKiB=start,compilerIdle=avail,
    verifiedPrerequisites=deps,pinsSHA=sh(pins),guards=caps)),flush=True)
if a.action=='preflight':raise SystemExit(0)
assert a.allocated==name and start>=startmin and avail and shutil.disk_usage(D).free>=4*2**30
assert not any(p.exists() or p.is_symlink() for p in (js,log,out))
c=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(T/'lean'),
   '--trust=0','--threads=1','-DwarningAsError=true','-o',out.name,s.name]
t=time.monotonic();peak,low,reason=0,start,None
with log.open('xb') as f:
    p=subprocess.Popen(c,env=env,cwd=D,stdout=f,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,start_new_session=True)
    try: cp=psutil.Process(p.pid)
    except psutil.Error: cp=None
    while p.poll() is None:
        try: procs=[cp,*cp.children(recursive=True)] if cp else []
        except psutil.Error:procs=[]
        rss=0
        for q in procs:
            try:rss+=q.memory_info().rss//1024
            except psutil.Error:pass
        peak=max(peak,rss);low=min(low,mem())
        if rss>top:reason='rss_cap'
        elif low<floor:reason='available_floor'
        elif time.monotonic()-t>=lim:reason='outer_deadline'
        if reason:
            try:os.killpg(p.pid,signal.SIGTERM)
            except ProcessLookupError:pass
            try:p.wait(timeout=2)
            except subprocess.TimeoutExpired:
                try:os.killpg(p.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                p.wait(timeout=6)
            break
        time.sleep(.2)
raw=log.read_text(errors='replace')
pairs=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",raw,re.M)
ax={n:[v.strip() for v in x.split(',') if v.strip()] for n,x in pairs}
diags=[u for u in raw.splitlines() if re.search(r'\b(error|warning)(?:\([^\r\n)]*\))?:',u,re.I)]
art=[[out.name,out.stat().st_size,sh(out)]] if out.is_file() and not out.is_symlink() else []
ok=p.returncode==0 and reason is None and bool(art) and not diags and len(pairs)==len(wanted) and set(ax)==wanted and all(set(z)<=AL for z in ax.values())
is_final=name=='WiderRaw23869ComparisonV9'
receipt=dict(module=name,source=[s.name,s.stat().st_size,sh(s)],toolchain=ver,pinsSHA=sh(pins),verifiedPrerequisites=deps,
             exit=p.returncode,guard=reason,peakRSSKiB=peak,startAvailableKiB=start,minAvailableKiB=low,wallSec=round(time.monotonic()-t,4),
             rawSHA256=sh(log),rawBytes=log.stat().st_size,parsedAudits=ax,diagnostics=diags,resultingArtifacts=art,strictVerified=ok,
             newComparisonCases=int(ok and is_final),officialStockVerified=False)
js.open('x').write(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
print('FINAL_V9_ACTUAL_SHA',sh(js),flush=True);print('FINAL_V9_ACTUAL',json.dumps(receipt,sort_keys=True),flush=True)
print(raw[-3500:],flush=True)
raise SystemExit(0 if ok else 1)
