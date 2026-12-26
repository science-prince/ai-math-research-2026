"""Exact generic residue bridge only; check action needs an explicit current allocation."""
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import json,re,os,time,psutil,subprocess,signal,shutil
D=Path(__file__).resolve().parent;B=D.parents[1];R=B.parents[1];F=R/'toolchain/formal-conjectures';T=R/'toolchain/lean-4.33.1-linux/bin';K=F/'.lake/packages'
C=B/'h2-local-adaptive-core-v75'; W=B/'h2-rank-wheel-min-product-lean-v1'; M1=B/'h2-n23869-global-unsigned-v1'; Z=B/'h2-rank-signed-bridge-v1'
N='WiderFibMod3RefinedShapeV2'
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h,b=None):
    assert p.is_file() and not p.is_symlink() and H(p)==h and (b is None or p.stat().st_size==b),p
    return p
def j(p,h):return json.loads(pin(p,h).read_bytes())
def mem():return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def active():return any(q.info.get('status')!='zombie' and q.info.get('name') in ('lean','lean4','lake') for q in psutil.process_iter(['name','status']))
S=pin(D/(N+'.lean'),'befc6c9415a76da7151faea340bee60da9a5ea881b20e27f7674f5ddeeb42fd9',5622); source=S.read_text()
auditNames=('refined_split','refined_nonsplit','refined_from_prime_residue')
assert tuple(re.findall(r'^#print axioms (\w+)$',source,re.M))==auditNames
expected={N+'.'+q for q in auditNames}; assert not re.search(r'^(?!\s*/)[^\n]*\b(sorry|admit|native_decide)\b',source,re.M)
pinned={}
for place,n,h in ((C,'core.restored.local.actual.json','799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'),
    (W,'generic-v1.local.actual.json','8b4892669b2a2ab1bfe8dce005686ccadbe23b66cb37ac410858f586b500af65'),
    (M1,'WiderGlobalUnsignedRankGateV1.local.actual.json','e78ee8055428f3ed7badfcababc4439a0baa36450520099dbfdba6f39dd2658e'),
    (Z,'WiderFibEvenRankScalarV2Draft.local.actual.json','49997e317a7cd403316032485f88f88bcef3be16a156706d993cc8606090e380'),
    (Z,'WiderFibEvenRankCongruenceV2Draft.local.actual.json','a3382f01d4aa39d920097d4ebece11dff3fedf6d8596b6a041662abbaf518f6c'),
    (Z,'WiderFibNeighborByEulerV4Draft.local.actual.json','df42fe9dbb2f0ed39ec68f8843991d524ddc00eda30e559c52d4d49488cb5ff8'),
    (Z,'WiderFibFiveCyclotomicV3Draft.local.actual.json','e20fd979feae4b94841f47ab912870151f5deb9268301148355521145cbe999c')):
    data=j(place/n,h);pinned[n]=h
    assert data['exit']==0 and data['guard'] is None and all(set(z)<={'propext','Classical.choice','Quot.sound'} for z in data['parsedAudits'].values())
    for fn,sz,h0 in data['resultingArtifacts']:pin(place/fn,h0,sz)
def git(p):return subprocess.check_output(['git','-C',str(p),'rev-parse','--verify','HEAD'],text=True,timeout=8).strip()
assert git(F)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and git(K/'mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
env={k:v for k,v in os.environ.items() if k in ('PATH','LANG','LC_ALL','TZ')}
env.update(PATH=str(T)+':'+env.get('PATH','/usr/bin:/bin'),GIT_ALLOW_PROTOCOL='',LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',
    LEAN_PATH=':'.join(map(str,[D,C,W,M1,Z,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())])))
ver=subprocess.check_output([str(T/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert ver=='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
ap=ArgumentParser();ap.add_argument('action',choices=('preflight','check'));ap.add_argument('--allocated',choices=(S.stem,));a=ap.parse_args()
CAP,FLOOR,MIN,TIME=4456448,1572864,6291456,90
start=mem(); idle=not active()
meta=dict(scope='Generic proof support only, no original case or official stock claim.',module=N,source=[S.name,S.stat().st_size,H(S)],
    pinnedPrerequisites=pinned,expectedAudits=sorted(expected),toolchain=ver,maxRSSKiB=CAP,minAvailableFloorKiB=FLOOR,requiredStartAvailableKiB=MIN,timeoutSec=TIME)
print('MOD3_REFINED_SIGN_PREFLIGHT',json.dumps(dict(meta,startAvailableKiB=start,compilerIdle=idle),sort_keys=True),flush=True)
if a.action=='preflight':raise SystemExit(0)
assert a.allocated==S.stem and start>=MIN and idle and shutil.disk_usage(D).free>=4*2**30
O=S.with_suffix('.olean');G=D/(S.stem+'.local.log');J=D/(S.stem+'.local.actual.json');assert not any(p.exists() or p.is_symlink() for p in (O,G,J))
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(T/'lean'),'--trust=0','--threads=1','-DwarningAsError=true','-o',O.name,S.name]
t=time.monotonic();peak,low,reason=0,start,None
with G.open('xb') as f:
    proc=subprocess.Popen(cmd,env=env,cwd=D,stdout=f,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,start_new_session=True)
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
okay=proc.returncode==0 and reason is None and bool(art) and not err and not pattern.sub('',raw).strip() and len(pairs)==len(expected) and set(ax)==expected and all(set(p)<={'propext','Classical.choice','Quot.sound'} for p in ax.values())
result=dict(meta,exit=proc.returncode,guard=reason,peakRSSKiB=peak,startAvailableKiB=start,minAvailableKiB=low,wallSec=round(time.monotonic()-t,4),
    rawBytes=G.stat().st_size,rawSHA256=H(G),digestOfGuardScript=H(Path(__file__)),parsedAudits=ax,diagnostics=err,resultingArtifacts=art,
    strictGenericVerified=okay,newComparisonCases=0,officialStockVerified=False)
J.open('x').write(json.dumps(result,sort_keys=True,indent=2)+'\n')
print('MOD3_REFINED_SIGN_ACTUAL_SHA',H(J),flush=True);print('MOD3_REFINED_SIGN_ACTUAL',json.dumps(result,sort_keys=True),flush=True)
print(raw[-2500:],flush=True)
raise SystemExit(0 if okay else 1)
