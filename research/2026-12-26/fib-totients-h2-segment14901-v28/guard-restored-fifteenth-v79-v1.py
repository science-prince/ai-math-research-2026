"""Guard one exact next proof interval against a byte-reproduced Lean core."""
from hashlib import sha256
from pathlib import Path
import argparse, json, os, psutil, re, shutil, signal, subprocess, time
P=Path(__file__).resolve().parent;ROOT=P.parents[1]
FC=ROOT/'toolchain/formal-conjectures';PK=FC/'.lake/packages';TOOL=ROOT/'toolchain/lean-4.33.1-linux/bin'
CORE=P/'h2-local-adaptive-core-v75';D=P/'h2-cached-segments-v79'
NS='WiderH2Segment14901';S=D/(NS+'.lean');H='a601ae0a99a7d12654bd077c669ec80571663cafa2e6ab20411e7730559231ad'
LS='cf69e66971fa748dd5c11088d298ac03500536f120b5d88ff1087c24f1fb9893'
coreActual='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
coreSource='20485ef28cd7e32835c4b043efb72535a082e683316b0d65be181fcaecd0f544'
coreBin='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
DCache='da5da65436d98bab8890b456428563bb897365b0b3852f8a5cb06dacbe1988f6'
auditRaw='f8cf85af50cd3fff8e90a6b0e8293ff23b2302bde896d6b0f389b71d699df2a5'
scope='Strict local next interval only, exact frozen source and byte-reproduced V75, never an official H2 verdict.'
def sha(f):return sha256(f.read_bytes()).hexdigest()
def j(f,h):
    b=f.read_bytes(); assert sha256(b).hexdigest()==h,f.name; return json.loads(b)
def mem():return int(next(s for s in Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:')).split()[1])
A=argparse.ArgumentParser();A.add_argument('phase',choices=('preflight','fifteenth'));opt=A.parse_args()
assert S.stat().st_size==15821 and sha(S)==H
assert S.read_text().splitlines()[0]=='import WiderH2AdaptiveDevCore'
ledger=j(P/'h2-verified-prefix-ledger-10400.actual.json',LS)
assert ledger['range']==[4501,14900] and ledger['total']==10400 and ledger['registeredH2Total']==27004
position=4501
for e in ledger['evidence']:
    assert e['interval']==[position,position+e['count']-1];position+=e['count']
assert position==14901
previous=j(D/'fourteenth-v27-modular.local.actual.json','7a26a3e8a8b33932a7038a5b4d0f5c1ffe1ae9187f1103a2e1a0d6316ce72ae8')
pbin=D/'WiderH2Segment14389ModularV27.olean'
assert previous['strictTrustedExactNextContiguous'] and previous['caseWindow']==[14389,14900] and previous['exit']==0 and previous['guard'] is None
assert previous['newContiguousH2Cases']==512 and previous['newUniqueH2Cases']==511 and previous['verifiedUniqueAfter']==10401 and ledger['evidence'][-1]['originalActualSHA256']=='7a26a3e8a8b33932a7038a5b4d0f5c1ffe1ae9187f1103a2e1a0d6316ce72ae8'
assert previous['resultingArtifacts']==[[pbin.name,768320,'7bd2528515171ef7a7d9a2e7a408c453a3d8192a216b5ac781ab1e6076719367']]
assert not pbin.is_symlink() and pbin.stat().st_size==768320 and sha(pbin)==previous['resultingArtifacts'][0][2]
assert sha(D/'fourteenth-v27-modular.local.log')==previous['rawSHA256']
Hard='77e052be0d1712bff55d14843b9c273ad2da7b819b83405a6b61a521cae527cd'
hr=j(D/'hard-n29204-row-v18.local.actual.json',Hard)
assert hr['strictTrustedFullOriginalRow'] and hr['exit']==0 and hr['guard'] is None and hr['caseWindow']==[29204,29204]
assert ledger['disjointEvidence'][0]['actualSHA256']==Hard and ledger['verifiedUniqueCases']==10401 and hr['noncontiguousNewCases']==1 and not hr['officialStockVerified']
hb=D/'WiderHardRow29204V18.olean'
assert hr['resultingArtifacts']==[[hb.name,15816,'fae5274f546fbca1fb957b3b2d81d7ec09b4cba7133264fa4e8970b0ba7a596e']]
assert hb.stat().st_size==15816 and not hb.is_symlink() and sha(hb)==hr['resultingArtifacts'][0][2]
assert sha(D/'hard-n29204-row-v18.local.log')==hr['rawSHA256']
M=j(D/'MANIFEST.json','f1eed047b9fcc4dd66dad522ab2e7478eaf06d804a2c92397d89118c34130d23')
data=next(z for z in M['segments'] if z['range']==[14901,15412])
want=NS+'.covered'
assert data['source']==[S.name,15821,H] and data['audit']==want
assert sha(P/'audit-restored-v79-next-inputs-v2.py')=='0f92b8ff2f8e9f81e23e7bf90557de2aef9729b98c1f73b649b3c04d3d245682'
a=j(P/'audit-restored-fifteenth-v79-inputs-v2.raw.log',auditRaw)
assert a['range']==[14901,15412] and a['cases']==512 and a['words']==16 and a['sourceSHA256']==H and a['priorLedgerSHA256']==LS
assert a['routePayloadSHA256']==data['routePayloadSHA256'] and a['residualRows']==sum(data['markerGroups'],[])
assert a['arithmeticRecordsSHA256']=='b29de08c24ec7873ded0ecbf0645aa38ef5b1b3222236795f6a765822254a94c' and a['residualCoprimeProbes']==3472 and a['residualRows']==[14984,15005,15049,15175,15308,15399]
C=j(CORE/'core.restored.local.actual.json',coreActual);CB=CORE/'WiderH2AdaptiveDevCore.olean'
assert C['exit']==0 and C['trustedLocalOnly'] and C['reproducedPreviousArtifact'] and C['guard'] is None and not C['diagnostics']
assert C['verifiedCacheActualSHA']==DCache and sha(CORE/'core.restored.local.log')==C['rawSHA256']
assert C['resultingArtifacts']==[[CB.name,6028464,coreBin]] and CB.stat().st_size==6028464 and sha(CB)==coreBin and not CB.is_symlink()
assert C['source'][2]==coreSource==sha(CORE/'WiderH2AdaptiveDevCore.lean')
allowed={'propext','Classical.choice','Quot.sound'}
assert set(C['parsedAudits'])=={'WiderH2Route.block_sound','WiderH2VerifiedChunk.sound','WiderH2WindowProd.glue','WiderResidualBatch.allCertified'}
assert all(set(v)<=allowed for v in C['parsedAudits'].values())
CACH=j(P/'targeted-v75-cache-v1.actual.json',DCache);assert CACH['exit']==0 and CACH['guard'] is None and CACH['allNamedArtifactsPresent']
for n,s,h in CACH['presentAfter']:
    o=PK/'mathlib/.lake/build/lib/lean'/(n.replace('.','/')+'.olean')
    assert o.stat().st_size==s and sha(o)==h
manifest=j(FC/'lake-manifest.json',CACH['pinManifestSHA256'])
libs=[CORE,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
ENV=dict(os.environ,PATH=str(TOOL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
def head(d):return subprocess.check_output(['git','-C',str(d),'rev-parse','--verify','HEAD'],env=ENV,text=True,timeout=8).strip()
assert head(FC)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert all(head(PK/r['name'])==r['rev'] for r in manifest['packages'])
v=subprocess.check_output([str(TOOL/'lean'),'--version'],env=ENV,text=True,timeout=8).strip()
assert v.startswith('Lean (version 4.33.1,') and '819816b2' in v
cap,floor,beg,seconds=4456448,1572864,6291456,180
print('PREFLIGHT',json.dumps({'source':[S.name,15821,H],'restoredExactCore':C['resultingArtifacts'][0],'restoredCoreActualSHA':coreActual,
 'priorLedgerSHA':LS,'disjointN29204ActualSHA':Hard,'arithmeticAuditSHA':auditRaw,'toolchain':v,'range':[14901,15412],
 'availableKiB':mem(),'startRequiredKiB':beg,'capKiB':cap,'floorKiB':floor,'deadlineSec':seconds,'scope':scope},sort_keys=True),flush=True)
if opt.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_RESTORED_FIFTEENTH_ALLOCATED')=='yes'
B=D/(NS+'.olean');L=D/'fifteenth-restored.local.log';J=D/'fifteenth-restored.local.actual.json'
assert not any(D.glob(NS+'.olean*')) and not L.exists() and not J.exists()
start=mem();assert start>=beg and shutil.disk_usage(D).free>=4*2**30
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(TOOL/'lean'),'--trust=0','--threads=1','-o',B.name,S.name]
t=time.monotonic();peak=0;low=start;stop=None
with L.open('xb') as out:
    q=subprocess.Popen(cmd,cwd=D,env=ENV,stdin=subprocess.DEVNULL,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
    m=psutil.Process(q.pid)
    while q.poll() is None:
        try:ds=[m,*m.children(recursive=True)]
        except psutil.Error:ds=[]
        rss=0
        for px in ds:
            try:rss+=px.memory_info().rss//1024
            except psutil.Error:pass
        peak=max(peak,rss);low=min(low,mem())
        if rss>cap:stop='rss_cap'
        elif low<floor:stop='available_floor'
        elif time.monotonic()-t>=seconds:stop='deadline'
        if stop:
            try:os.killpg(q.pid,signal.SIGTERM)
            except ProcessLookupError:pass
            try:q.wait(timeout=2)
            except subprocess.TimeoutExpired:
                try:os.killpg(q.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                q.wait(timeout=5)
            break
        time.sleep(.20)
raw=L.read_text(errors='replace')
hits=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw,re.S)
aud={k:[x.strip() for x in v.split(',') if x.strip()] for k,v in hits}
diag=[x for x in raw.splitlines() if re.search(r'\b(warning|error)(?:\([^\r\n)]*\))?:',x,re.I)]
art=[B.name,B.stat().st_size,sha(B)] if B.is_file() and not B.is_symlink() else None
clean=q.returncode==0 and stop is None and not diag and len(hits)==1 and set(aud)=={want} and set(aud[want])<=allowed and art is not None and sha(CB)==coreBin and sha(S)==H
z={'scope':scope,'startAvailableKiB':start,'actualPeakRSSKiB':peak,'actualMinAvailableKiB':low,'elapsedSec':round(time.monotonic()-t,3),
 'capKiB':cap,'deadlineSec':seconds,'floorKiB':floor,'exit':q.returncode,'guard':stop,'diagnostics':diag,'parsedAudits':aud,
 'trustedLocalOnly':clean,'caseWindow':[14901,15412],'source':[S.name,15821,H],'rawBytes':L.stat().st_size,'rawSHA256':sha(L),
 'restoredCoreActualSHA':coreActual,'verifiedCoreArtifact':C['resultingArtifacts'][0],'verifiedCacheActualSHA':DCache,
 'independentAuditSHA':auditRaw,'routePayloadSHA256':a['routePayloadSHA256'],'resultingArtifacts':[art] if art else [],
 'previousLedgerSHA':LS,'verifiedStrictCasesBefore':10400,'newCases':512 if clean else 0,'separatelyVerifiedDisjointCases':1,'disjointN29204ActualSHA':Hard,'verifiedUniqueCasesAfter':10913 if clean else 10401,'officialStockVerified':False}
with J.open('x') as f:json.dump(z,f,sort_keys=True,indent=2);f.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True);print('ACTUAL_SHA256',sha(J),flush=True);print('RAW_TAIL',raw[-3000:],flush=True)
raise SystemExit(0 if clean else 1)
