"""Run one authorized, exact local join. Never modifies prior artifacts or work counters."""
from pathlib import Path
from hashlib import sha256
import json,os,psutil,re,shutil,signal,subprocess,sys,time
Q=Path(__file__).resolve().parent; P=Q.parent; R=P.parents[1]
F=R/'toolchain/formal-conjectures'; K=F/'.lake/packages'; T=R/'toolchain/lean-4.33.1-linux/bin'
S=Q/'WiderV3FirstComplementV1.lean';A=Q/'join.local.actual.json';G=Q/'join.local.log';O=S.with_suffix('.olean')
B=Q/'TRANSITIVE-CLOSURE.json'
AL={'propext','Classical.choice','Quot.sound'}
assert sys.argv[1:]==['--allocated','first-complement']
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):
    assert p.is_file() and not p.is_symlink() and sha(p)==h,p
    return p
meta=pin(Q/'STATIC-MANIFEST.json','a645fe90483ccf771df1baaff5871cda5ba865ea04bb31702704e183e8636768')
d=json.loads(meta.read_bytes()); assert d['range']==[13365,19412] and d['count']==6048
assert d['source']==[S.name,S.stat().st_size,sha(S)]
assert not any(p.exists() or p.is_symlink() for p in (A,G,O,B))
paths=[P/b for b in ('h2-cached-segments-v79','h2-cached-segment16949-v32-split','h2-local-adaptive-core-v75','h2-rank-wheel-min-product-lean-v1')]
receipts={}
for dd in paths:
    for p in dd.glob('*.local.actual.json'):
        j=json.loads(p.read_bytes())
        if j.get('exit')!=0 or j.get('guard') or j.get('diagnostics') or j.get('officialStockVerified'):continue
        if not j.get('parsedAudits') or any(not set(x)<=AL for x in j['parsedAudits'].values()):continue
        if not j.get('rawSHA256'):continue
        for a in j.get('resultingArtifacts',[]):
            if len(a)==3 and a[0].endswith('.olean'):receipts.setdefault(tuple(a),[]).append((p,j))
closure={}
def visit(key):
    if key in closure:return
    [p]=[x/(key+'.lean') for x in paths if (x/(key+'.lean')).is_file()]
    h=sha(p);o=p.with_suffix('.olean')
    art=(o.name,o.stat().st_size,sha(o))
    choices=[]
    for a,j in receipts.get(art,[]):
        if j.get('source',[])[-1:]!=[h]:continue
        g=a.with_name(a.name.replace('.actual.json','.log'))
        if g.is_file() and sha(g)==j['rawSHA256']:
            choices.append((a,j,g))
    assert choices,(key,h,art)
    a,j,g=sorted(choices,key=lambda s:str(s[0]))[0]
    imports=[x.split()[1] for x in p.read_text().splitlines() if x.startswith('import Wider')]
    def row(z):return [str(z.relative_to(P)),z.stat().st_size,sha(z)]
    closure[key]=dict(source=row(p),artifact=row(o),actual=row(a),log=row(g),axioms=j['parsedAudits'],imports=imports)
    for x in imports:visit(x)
for x in d['imports']:
    key=x['proof'].split('.')[0]
    visit(key)
    assert closure[key]['artifact']==x['artifact'] and closure[key]['source'][2]==x['sourceSHA256']
    assert closure[key]['actual'][2]==x['actualReceiptSHA256']
assert len(closure)==25
prior=P/'h2-v3-first-complement-local'
pin(prior/'join.local.actual.json','b8becf731600733b7b5e902ddf0702049e4d310a4c033f0824158b149e9330ac')
B.open('x').write(json.dumps(dict(modules=closure),sort_keys=True,indent=2)+'\n')
assert sha(B)==sha(prior/'TRANSITIVE-CLOSURE.json')=='0449d1f30412644bff85e2c63bc0cffda325b16249c11345d8819a5280f4e2ca'
def mem():return int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
def competing():
    for p in psutil.process_iter(['name','status']):
        if p.info.get('status')!='zombie' and (p.info.get('name') or '') in ('lean','lean4','lake'):return True
    return False
def git(path):return subprocess.check_output(['git','-C',str(path),'rev-parse','--verify','HEAD'],text=True,timeout=8).strip()
assert git(F)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert git(K/'mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
env={k:os.environ[k] for k in ('PATH','LANG','LC_ALL','TZ') if k in os.environ}
env.update(PATH=str(T)+':'+env.get('PATH','/usr/bin:/bin'),
           LEAN_PATH=':'.join(map(str,[*paths,F/'.lake/build/lib/lean',*sorted(p for p in K.glob('*/.lake/build/lib/lean') if p.is_dir())])),
           LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
ver=subprocess.check_output([str(T/'lean'),'--version'],text=True,timeout=8).strip()
assert ver.startswith('Lean (version 4.33.1,') and '819816b2' in ver
cap,floor,ready,limit=4456448,1572864,6291456,150
start=mem()
assert start>=ready and not competing() and shutil.disk_usage(Q).free>=2*2**30
print('JOIN_PREFLIGHT',start,'KiB',len(closure),'exact project imports',sha(B),flush=True)
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',
     str(T/'lean'),'--trust=0','--threads=1','-DwarningAsError=true','-o',O.name,S.name]
t=time.monotonic();low=start;peak=0;stop=None
with G.open('xb') as f:
    p=subprocess.Popen(cmd,cwd=Q,env=env,stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
    pr=psutil.Process(p.pid)
    while p.poll() is None:
        try:children=[pr]+pr.children(recursive=True)
        except psutil.Error:children=[]
        cur=0
        for c in children:
            try:cur+=c.memory_info().rss//1024
            except psutil.Error:pass
        peak=max(peak,cur);low=min(low,mem())
        if cur>cap:stop='rss_cap'
        elif low<floor:stop='available_floor'
        elif time.monotonic()-t>=limit:stop='deadline'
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
raw=G.read_text(errors='replace')
aud=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",raw,re.M)
ax={k:[a.strip() for a in v.split(',') if a.strip()] for k,v in aud}
diags=[x for x in raw.splitlines() if re.search(r'\b(error|warning)(?:\([^\r\n)]*\))?:',x,re.I)]
names={f'WiderV3FirstComplementV1.{a}' for a in ('unconditional','firstComplement')}
ok=(p.returncode==0 and not stop and len(aud)==2 and set(ax)==names and not diags and
    O.is_file() and not O.is_symlink() and all(set(a)<=AL for a in ax.values()) and sha(S)==d['source'][2])
res=dict(range=d['range'],previouslyCheckedCases=d['count'],newCases=0,unmodifiedV3CandidateSHA=d['candidateSHA256'],
    verbatimH2SHA=d['verbatimV3H2DefinitionSHA256'],source=d['source'],manifestSHA=sha(meta),pinnedProjectClosureSHA=sha(B),
    standAloneLocalH2AssemblyVerified=ok,officialStockVerified=False,exit=p.returncode,guard=stop,
    warnings=diags,parsedAudits=ax,compiler=ver,capKiB=cap,floorKiB=floor,deadlineSec=limit,startAvailableKiB=start,
    minAvailableKiB=low,peakRSSKiB=peak,elapsedSec=round(time.monotonic()-t,4),rawSHA256=sha(G),
    resultingArtifact=[O.name,O.stat().st_size,sha(O)] if O.is_file() else None)
A.open('x').write(json.dumps(res,sort_keys=True,indent=2)+'\n')
print('JOIN_ACTUAL',json.dumps(res,sort_keys=True),flush=True)
print('JOIN_ACTUAL_SHA',sha(A),flush=True)
print('JOIN_RAW',raw[-2500:],flush=True)
raise SystemExit(0 if ok else 1)
