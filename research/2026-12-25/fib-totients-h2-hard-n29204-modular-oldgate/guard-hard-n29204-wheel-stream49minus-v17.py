"""Prove the final exact r49 minus progression, never a whole wheel or comparison."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,psutil,re,shutil,signal,subprocess,time
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
R=P.parents[1];FC=R/'toolchain/formal-conjectures';PK=FC/'.lake/packages';TL=R/'toolchain/lean-4.33.1-linux/bin'
NS='WiderWheelStream49MinusV17';S=D/(NS+'.lean')
H='cb22c70cef03dd040b5353257319ce21ae0e86b539148d73d6be1fd30ccf8f2b'
A='bf8b9b6b3740a978e5afbda3b1999ed0f00f487a54684494cb2a7b86d2ee7edf'
CO='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
CB='8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8'
CH='da5da65436d98bab8890b456428563bb897365b0b3852f8a5cb06dacbe1988f6'
PL='8b44bbdb1f3ae1b037609f5ed00912b8ee249091ea03da42e72b0e7b5d97e528'
B=C/'WiderH2AdaptiveDevCore.olean'
stages=[f'phase{i}' for i in range(36)]+['all143','original49Minus']
want={NS+'.'+s for s in stages};allowed={'propext','Classical.choice','Quot.sound'}
sha=lambda q:sha256(q.read_bytes()).hexdigest()
def pin(q,h):assert sha(q)==h,q.name
def js(q,h):pin(q,h);return json.loads(q.read_bytes())
assert S.stat().st_size==10667 and sha(S)==H and S.read_text().splitlines()[0]=='import WiderWheelEligible29204V13'
pin(P/'prepare-hard-n29204-modular-v4.py','8e5728cf90b30dc059a1e07d69ea24db008547167049beb54e1882eb4d6bd4b3')
a=js(P/'hard-n29204-modular-v4-static.raw.log',A)
assert a['caseIndex']==29204 and a['fullFibBits']==20274 and a['maxModulusBits']==261
assert a['blockCount']==13 and a['gcdRemainders']==[1]*13 and not a['isFullRow']
ad=js(P/'hard-n29204-modular-v7v8-static.json','f9e077d4b44f24a78d209f40a3b556f0f65b14e7d0919af663e290d1e3ecefc3')
assert ad['sameNumericalData']
td=js(P/'hard-n29204-prime-v9v10-static.json','a47b9d2a23c9bdbe8b1efdfe5a6dcd164f90bea248db901e3e879e9e40f60dd0')
assert td['trialAlgorithmIdenticalToV75Private'] and td['trialFuel']==1450
a0=(D/td['primalitySource'][0]).read_bytes();assert sha256(a0).hexdigest()==td['primalitySource'][2];f0=a0[a0.index(b'private def tdLoop'):a0.index(b'set_option maxRecDepth 60000 in\nset_option maxHeartbeats 8000000 in\ntheorem exactTrialKeys')].rstrip()+b'\n\n'
coreText=(C/'WiderH2AdaptiveDevCore.lean').read_bytes()
i0=coreText.index(b'namespace WiderOneResidual');j0=coreText.index(b'private def tdLoop',i0);k0=coreText.index(b'private def quickList',j0)
assert f0==coreText[j0:k0] and sha256(f0).hexdigest()==td['trialAlgorithmSHA256']
o8=js(D/'hard-n29204-modular-v8.local.actual.json',td['previousV8GuardActualSHA'])
assert o8['guard']=='rss_cap' and o8['rawBytes']==0 and not o8['parsedAudits'] and not o8['strictTrustedSmallGateOnly']
pin(D/'hard-n29204-modular-v8.local.log',o8['rawSHA256'])
pin(D/'WiderModularStrip29204V6.lean',ad['sourcePrefixFromV6SHA256'])
uv=js(D/'hard-n29204-modular-v6.local.actual.json',ad['previousV6ActualSHA'])
assert uv['guard']=='rss_cap' and uv['exit']==-15 and not uv['strictTrustedSmallGateOnly']
assert set(uv['parsedAudits'])=={'WiderModularStrip29204V6.'+x for x in ['dSmall','allGood','blocksGood',*[f'modular{i}' for i in range(7)]]}
assert not uv['resultingArtifacts'] and not uv['diagnostics']
pin(D/'hard-n29204-modular-v6.local.log',uv['rawSHA256'])
G='041113794da31cd8d10f157247749bebc8e44382e2d6f37b090370860bf64e64'
ga=js(D/'modular-generic-v4.local.actual.json',G)
assert ga['strictTrustedGenericToyOnly'] and ga['exit']==0 and ga['guard'] is None and not ga['diagnostics']
assert ga['verifiedCoreActualSHA']==CO and ga['toyIndex']==9
pin(D/'modular-generic-v4.local.log',ga['rawSHA256'])
gb=D/'WiderModularStripGenericV4.olean'
assert ga['resultingArtifacts']==[[gb.name,290744,'f069972f51a96b3291d975fbda0f040e83ec1b653a715159fe83be4ebfee01a7']]
assert gb.stat().st_size==290744 and not gb.is_symlink()
pin(gb,ga['resultingArtifacts'][0][2])
pin(D/'WiderModularStripGenericV4.lean',ga['source'][2])
assert set(ga['parsedAudits'])=={'WiderModularStripGenericV4.'+x for x in ('stripManyExact','certificateSound','splitCertificate','toyData','toyUnchanged')}
assert all(set(z)<=allowed for z in ga['parsedAudits'].values())
DG='25bc511865c10a51f86a7f5ebee34f05f3af656c41801d726cddab0a4fcebec0'
da=js(D/'hard-n29204-modular-v7-data.local.actual.json',DG)
assert da['strictTrustedDataAndGenericOnly'] and da['exit']==0 and da['guard'] is None and not da['diagnostics']
assert da['source']==ad['dataAndGeneric'] and da['verifiedGenericActualSHA']==G and da['inputAuditSHA']==A
pin(D/'hard-n29204-modular-v7-data.local.log',da['rawSHA256'])
db=D/'WiderModularData29204V7.olean'
assert da['resultingArtifacts']==[[db.name,221296,'5bc5a4561453c6dc94821e6b5b044a527ef066f66899d73805547aab03a62fcf']]
assert db.stat().st_size==221296 and not db.is_symlink()
pin(db,da['resultingArtifacts'][0][2])
pin(D/da['source'][0],da['source'][2])
assert set(da['parsedAudits'])=={'WiderModularData29204V7.'+x for x in ['dSmall','factorsExact','allGood','blocksGood','directWithoutUnsplitResidue',*[f'modular{i}' for i in range(7)]]}
assert all(set(z)<=allowed for z in da['parsedAudits'].values())
PG='daffc139c2237a9263b8ec92f1a94be77c19a85710d0dfabebdd0c814f32f924'
pa=js(D/'hard-n29204-prime-v9.local.actual.json',PG)
assert pa['strictTrustedPrimesOnly'] and pa['exit']==0 and pa['guard'] is None and not pa['diagnostics']
assert pa['source']==td['primalitySource'] and pa['verifiedV7DataActualSHA']==DG
pin(D/'hard-n29204-prime-v9.local.log',pa['rawSHA256'])
pb=D/'WiderHardPrime29204V9.olean'
assert pa['resultingArtifacts']==[[pb.name,129256,'c32f10dc3ca83c13463efdf09fb1ef68411626445bb63e1021e254e9fd437a82']]
assert pb.stat().st_size==129256 and not pb.is_symlink()
pin(pb,pa['resultingArtifacts'][0][2])
assert pa['parsedAudits']=={'WiderHardPrime29204V9.exactTrialKeys':[],'WiderHardPrime29204V9.keysPrime':['propext','Classical.choice','Quot.sound']}
OG='d78cb80aec299a53dd25100caf782e7118b84318a1a7733894e73d3d3f926137'
oa=js(D/'hard-n29204-modular-v10.local.actual.json',OG)
assert oa['strictTrustedSmallGateOnly'] and oa['exit']==0 and oa['guard'] is None and not oa['diagnostics']
assert oa['source']==td['actualAssemblySource'] and oa['verifiedV9PrimeActualSHA']==PG
pin(D/'hard-n29204-modular-v10.local.log',oa['rawSHA256'])
ob=D/'WiderOldSmallGate29204V10.olean'
assert oa['resultingArtifacts']==[[ob.name,22632,'b6563876a2beb38571d7a305c9d83cd28ce8f92003d175e61a24e91a9d12e44e']]
assert ob.stat().st_size==22632 and not ob.is_symlink()
pin(ob,oa['resultingArtifacts'][0][2])
pin(D/oa['source'][0],oa['source'][2])
assert set(oa['parsedAudits'])=={'WiderOldSmallGate29204V10.'+x for x in ('exactTypedPair','exactCofactor','exactOldSmallGate')}
assert all(set(z)<=allowed for z in oa['parsedAudits'].values())
WA='28d410740ab9f18eecdf2444553ad6058d6fb29d62670c898ecf9f76f518aa98'
wa=js(P/'hard-n29204-wheel-slices-v11-static.raw.log',WA)
pin(P/'audit-hard-n29204-wheel-slices-v11.py','f0c115e6747038168ab2803407784c9222d7bcd4b2a28b044ff3c98b608a00b7')
assert wa['index']==29204 and wa['cutoff']==1793133 and wa['divisorBits']==130
assert [x[:3] for x in wa['fixedActualSamples']]==[[5,16200,14],[6,16400,29],[7,16500,56]]
assert all(z['wheelCells']==20982 for z in wa['results'])
WG='af0f9f00dc9d9bb3114d952dfe1d2e23db678fc387637639f85a4b62a2eb4800'
ww=js(D/'hard-n29204-wheel-slices-v11.local.actual.json',WG)
assert ww['strictTrustedWheelSamplesAndGapOnly'] and ww['exit']==0 and ww['guard'] is None and not ww['diagnostics']
assert ww['wheelNumericReplaySHA']==WA and ww['verifiedV10OldGateActualSHA']==OG
pin(D/'hard-n29204-wheel-slices-v11.local.log',ww['rawSHA256'])
wb=D/'WiderWheelSlices29204V11.olean'
assert ww['resultingArtifacts']==[[wb.name,119864,'13c8789bc3cc0ae0ae44bd4d357f61da7dc56425da54c92f3bdf6efd9ba74837']]
assert wb.stat().st_size==119864 and not wb.is_symlink()
pin(wb,ww['resultingArtifacts'][0][2]);pin(D/ww['source'][0],ww['source'][2])
assert set(ww['parsedAudits'])=={'WiderWheelSlices29204V11.'+x for x in ['quotientBlockSound','emptyTail','coprimeTreeFromSlices','exactOldProgressionBySlices','actualOldGap','sample32','sample64','sample128']}
assert all(set(z)<=allowed for z in ww['parsedAudits'].values())
EA='234fd06a4295fced623585405124dbbd123b7576f59dc31c47b6c366fb167089'
ee=js(P/'hard-n29204-wheel-eligible-v12-static.json',EA)
assert ee['source']==['WiderWheelEligible29204V12.lean',6627,'184f635afc91471eef30cc7062ab40881cbd975f01186827ce0ee05b7c476908'] and ee['actualEligible']==[49,149] and ee['smallThreshold']==196
assert ee['stream']==[98,1,11,18298,143] and ee['D']<ee['F196'] and not ee['verifiedRow']
assert [r[:2] for r in ee['firstEight']]==[[i,11+128*i] for i in range(8)]
assert max(r[2] for r in ee['firstEight'])==1093
EL='97a1e8689bec669d5292e75a4059f74906c52c4d38cdee44f37794f48fa9af96'
el=js(D/'hard-n29204-wheel-eligible-v13.local.actual.json',EL)
assert el['strictTrustedEligibleAndEightSlicesOnly'] and el['exit']==0 and el['guard'] is None and not el['diagnostics']
assert el['firstEightNumericReplaySHA']==EA and el['verifiedV11WheelBridgeActualSHA']==WG
pin(D/'hard-n29204-wheel-eligible-v13.local.log',el['rawSHA256'])
eb=D/'WiderWheelEligible29204V13.olean'
assert el['resultingArtifacts']==[[eb.name,199648,'89f71d632108313c15360d50360c506a8b4e3be6345977cd276e8b4a2ccc81d2']]
assert eb.stat().st_size==199648 and not eb.is_symlink()
pin(eb,el['resultingArtifacts'][0][2]);pin(D/el['source'][0],el['source'][2])
assert set(el['parsedAudits'])=={'WiderWheelEligible29204V13.'+x for x in ['survivorWithoutLargeFib','exactEligibleBridge','cFactor','cCoprimeDivisor','eligibleLiteral','oldEligible','oldWheelByFour','batch0','batch1','firstEightVerified']}
assert all(set(z)<=allowed for z in el['parsedAudits'].values())
STR='95ed8f82a8ed6dcc827b29bf58a1de2605b97883bf9d4f821bd2e729f3a00a2a'
st=js(P/'hard-n29204-wheel-stream49minus-v17-static.json',STR)
pin(P/'prepare-hard-wheel-remaining-v15-v17.py','51a4eff386b5d78952563447b5f3d4256b131e1ef7ce6ad48a7cd36bc362fc16')
assert st['source']==[S.name,10667,H] and st['wheelReplaySHA']==WA
assert st['stream']==[49,98,97,10,18297,7,143] and st['exactWheelCells']==8184 and not st['completeWheel'] and not st['completeRow']
assert st['groups']==[[i,min(4,143-i)] for i in range(0,143,4)] and st['reusedVerifiedPrefix']==0
assert [t[:2] for t in st['independentExactValues']]==[[i,10+128*i] for i in range(143)]
assert sum(t[2] for t in st['independentExactValues'])==8184 and max(t[3] for t in st['independentExactValues'])==1373
P14='f9eff954b525e2067724abc45e92d1baf5f9915c902d26b926a42f564a69e182'
pm=js(D/'hard-n29204-wheel-stream149plus-v14.local.actual.json',P14)
assert pm['strictTrustedOneProgressionOnly'] and pm['exit']==0 and pm['guard'] is None and not pm['diagnostics']
assert pm['stream149PlusReplaySHA']=='0459545e869ff599e307c1d542eddc03520810ea3ba1d7301df00b0ea376e99c'
assert pm['verifiedV13EligibleActualSHA']==EL and pm['noncontiguousNewCases']==0
assert 'WiderWheelStream149PlusV14.original149Plus' in pm['parsedAudits']
pin(D/'hard-n29204-wheel-stream149plus-v14.local.log',pm['rawSHA256'])
pbin=D/'WiderWheelStream149PlusV14.olean'
assert pm['resultingArtifacts']==[[pbin.name,93440,'7769eccfc3bb745067c5466b1953863fcd575b5973c6a8fcebbe807522c80dd5']]
assert pbin.stat().st_size==93440 and not pbin.is_symlink()
pin(pbin,pm['resultingArtifacts'][0][2])
P15='4d13e3a974afbbbe5ffc7deae0d270bc30c0e943f38bb437bc1c40ee1e17b687'
pn=js(D/'hard-n29204-wheel-stream149minus-v15.local.actual.json',P15)
assert pn['strictTrustedOneProgressionOnly'] and pn['exit']==0 and pn['guard'] is None and not pn['diagnostics']
assert pn['stream149MinusReplaySHA']=='7c817b97487dfdcecbd9e41b82a70d7ea5e6ca89738f38a30058eeae7a9b0a05'
assert pn['previous149PlusActualSHA']==P14 and pn['verifiedV13EligibleActualSHA']==EL and pn['noncontiguousNewCases']==0
assert 'WiderWheelStream149MinusV15.original149Minus' in pn['parsedAudits']
pin(D/'hard-n29204-wheel-stream149minus-v15.local.log',pn['rawSHA256'])
nbin=D/'WiderWheelStream149MinusV15.olean'
assert pn['resultingArtifacts']==[[nbin.name,93616,'37ca734856ed25f1bb2a8b7b58537d05b7711e483b328192048c1765da369355']]
assert nbin.stat().st_size==93616 and not nbin.is_symlink()
pin(nbin,pn['resultingArtifacts'][0][2])
P16='84e394cb9d66bd0bc9dca364a138578d61fa20f18eccd29d99071b87de87de5d'
pp=js(D/'hard-n29204-wheel-stream49plus-v16.local.actual.json',P16)
assert pp['strictTrustedOneProgressionOnly'] and pp['exit']==0 and pp['guard'] is None and not pp['diagnostics']
assert pp['stream49PlusReplaySHA']=='06918262030a85c8b8c4647929dd7df031a3bde65cf37907d794e4dad8d5f761'
assert pp['previous149MinusActualSHA']==P15 and pp['verifiedV13EligibleActualSHA']==EL and pp['noncontiguousNewCases']==0
assert set(pp['parsedAudits'])=={'WiderWheelStream49PlusV16.'+x for x in [*[f'phase{i}' for i in range(34)],'prefix8','all143','original49Plus']}
assert all(set(ans)<=allowed for ans in pp['parsedAudits'].values())
pin(D/'hard-n29204-wheel-stream49plus-v16.local.log',pp['rawSHA256'])
qbin=D/'WiderWheelStream49PlusV16.olean'
assert pp['resultingArtifacts']==[[qbin.name,147920,'cacfc1e8d6e486aeb9a255434c9e5bd27bc56041969e4e3d050e43abd8732f87']]
assert qbin.stat().st_size==147920 and not qbin.is_symlink()
pin(qbin,pp['resultingArtifacts'][0][2]);pin(D/pp['source'][0],pp['source'][2])
prevMod=js(D/'hard-n29204-modular-v3.local.actual.json','38001ea72297800381ce7ca166b43ad75f40757fed5fe125f1e461581c312a6e')
assert prevMod['guard']=='rss_cap' and not prevMod['strictTrustedSmallGateOnly'] and prevMod['diagnostics']
prev=js(D/'hard-n29204-v1.local.actual.json','d37318aaa484edd39c10bea81546547a1ac30098776550ef3c387a5348236c17')
assert prev['guard']=='rss_cap' and not prev['resultingArtifacts'] and prev['caseWindow']==[29204,29204]
assert set(prev['parsedAudits'])=={'WiderHardCase29204V1.boundGate','WiderHardCase29204V1.primeGate'}
pin(D/'hard-n29204-v1.local.log',prev['rawSHA256'])
led=js(P/'h2-verified-prefix-ledger-6304.actual.json',PL)
assert led['range']==[4501,10804] and led['total']==6304 and led['registeredH2Total']==27004
co=js(C/'core.restored.local.actual.json',CO)
assert co['exit']==0 and co['guard'] is None and co['reproducedPreviousArtifact'] and co['trustedLocalOnly']
assert co['resultingArtifacts']==[[B.name,6028464,CB]] and B.stat().st_size==6028464 and not B.is_symlink()
pin(B,CB);pin(C/'core.restored.local.log',co['rawSHA256']);pin(C/'WiderH2AdaptiveDevCore.lean',co['source'][2])
ca=js(P/'targeted-v75-cache-v1.actual.json',CH)
assert ca['exit']==0 and not ca['guard'] and ca['allNamedArtifactsPresent'] and len(ca['presentAfter'])==7
for n,dig,h in ca['presentAfter']:
    o=PK/'mathlib/.lake/build/lib/lean'/(n.replace('.','/')+'.olean')
    assert o.stat().st_size==dig;pin(o,h)
m=js(FC/'lake-manifest.json',ca['pinManifestSHA256'])
libs=[D,C,FC/'.lake/build/lib/lean',*sorted(x for x in PK.glob('*/.lake/build/lib/lean') if x.is_dir())]
env=dict(os.environ,PATH=str(TL)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,libs)),LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='')
def head(d):return subprocess.check_output(['git','-C',str(d),'rev-parse','--verify','HEAD'],env=env,text=True,timeout=8).strip()
assert head(FC)=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert len(m['packages'])==9 and all(head(PK/r['name'])==r['rev'] for r in m['packages'])
tool=subprocess.check_output([str(TL/'lean'),'--version'],env=env,text=True,timeout=8).strip()
assert tool.startswith('Lean (version 4.33.1,') and '819816b2' in tool
mem=lambda:int(next(x for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')).split()[1])
cap,floor,ready,deadline=3670016,1572864,6291456,75
parser=argparse.ArgumentParser();parser.add_argument('phase',choices=('preflight','stream'));args=parser.parse_args()
base={'scope':'Exact original r49 minus progression [10,18297), 143 new 128-cell slices in 36 groups; one stream only, no full wheel or count.',
      'source':[S.name,10667,H],'caseIndex':29204,'verifiedGenericActualSHA':G,'verifiedGenericArtifact':ga['resultingArtifacts'][0],'verifiedV7DataActualSHA':DG,'verifiedV7DataArtifact':da['resultingArtifacts'][0],'verifiedV9PrimeActualSHA':PG,'verifiedV9PrimeArtifact':pa['resultingArtifacts'][0],'verifiedV10OldGateActualSHA':OG,'verifiedV10OldGateArtifact':oa['resultingArtifacts'][0],'wheelNumericReplaySHA':WA,'stream49MinusReplaySHA':STR,'previous49PlusActualSHA':P16,'previous49PlusArtifact':pp['resultingArtifacts'][0],'previous149MinusActualSHA':P15,'previous149MinusArtifact':pn['resultingArtifacts'][0],'previous149PlusActualSHA':P14,'previous149PlusArtifact':pm['resultingArtifacts'][0],'verifiedV13EligibleActualSHA':EL,'verifiedV13EligibleArtifact':el['resultingArtifacts'][0],'verifiedV11WheelBridgeActualSHA':WG,'verifiedV11WheelBridgeArtifact':ww['resultingArtifacts'][0],'verifiedCoreActualSHA':CO,'verifiedCoreArtifact':co['resultingArtifacts'][0],
      'inputAuditSHA':A,'priorLedgerSHA':PL,'contiguousTotalUnchanged':6304,'toolchain':tool,'capKiB':cap,
      'floorKiB':floor,'requiredStartKiB':ready,'deadlineSec':deadline,'expectedAudits':sorted(want)}
print('PREFLIGHT',json.dumps(dict(base,availableKiB=mem()),sort_keys=True),flush=True)
if args.phase=='preflight':raise SystemExit(0)
assert os.environ.get('WIDER_WHEEL_STREAM49MINUS_V17_ALLOCATED')=='yes'
bin=D/(NS+'.olean');log=D/'hard-n29204-wheel-stream49minus-v17.local.log';res=D/'hard-n29204-wheel-stream49minus-v17.local.actual.json'
assert not any(D.glob(NS+'.olean*')) and not log.exists() and not res.exists()
first=mem();assert first>=ready and shutil.disk_usage(D).free>=4*2**30
cmd=['nice','-n','19','taskset','-c',str(min(os.sched_getaffinity(0))),'stdbuf','-oL','-eL',str(TL/'lean'),'--trust=0','--threads=1','-o',bin.name,S.name]
t=time.monotonic();low=first;peak=0;stop=None;observed={}
regex=r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$"
def seeing(p,rss):
    s=time.monotonic()-t
    for n,_ in re.findall(regex,p.read_text(errors='replace'),re.M):
        if n not in observed:
            observed[n]=[round(s,3),rss]
            print('GATE',n,*observed[n],flush=True)
with log.open('xb') as out:
    q=subprocess.Popen(cmd,cwd=D,env=env,stdout=out,stderr=subprocess.STDOUT,stdin=subprocess.DEVNULL,start_new_session=True)
    x=psutil.Process(q.pid)
    while q.poll() is None:
        try:ps=[x,*x.children(recursive=True)]
        except psutil.Error:ps=[]
        rss=0
        for u in ps:
            try:rss+=u.memory_info().rss//1024
            except psutil.Error:pass
        low=min(low,mem());peak=max(peak,rss)
        seeing(log,rss)
        if rss>cap:stop='rss_cap'
        elif low<floor:stop='available_floor'
        elif time.monotonic()-t>=deadline:stop='deadline'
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
seeing(log,None)
raw=log.read_text(errors='replace');hits=re.findall(regex,raw,re.M)
au={k:[v.strip() for v in b.split(',') if v.strip()] for k,b in hits}
di=[l for l in raw.splitlines() if re.search(r'\b(warning|error)(?:\([^\r\n)]*\))?:',l,re.I)]
b=[bin.name,bin.stat().st_size,sha(bin)] if bin.is_file() and not bin.is_symlink() else None
g=q.returncode==0 and stop is None and not di and set(au)==want and len(hits)==len(want) and all(set(v)<=allowed for v in au.values()) and b is not None and sha(S)==H and sha(B)==CB and sha(gb)==ga['resultingArtifacts'][0][2] and sha(db)==da['resultingArtifacts'][0][2] and sha(pb)==pa['resultingArtifacts'][0][2] and sha(ob)==oa['resultingArtifacts'][0][2] and sha(wb)==ww['resultingArtifacts'][0][2] and sha(eb)==el['resultingArtifacts'][0][2] and sha(nbin)==pn['resultingArtifacts'][0][2] and sha(pbin)==pm['resultingArtifacts'][0][2] and sha(qbin)==pp['resultingArtifacts'][0][2]
z=dict(base,actualElapsedSec=round(time.monotonic()-t,3),actualPeakRSSKiB=peak,minAvailableKiB=low,startAvailableKiB=first,
  guard=stop,exit=q.returncode,diagnostics=di,parsedAudits=au,axMarkerFirstObservedSecAndRSSKiB=observed,
  resultingArtifacts=[b] if b else [],rawBytes=log.stat().st_size,rawSHA256=sha(log),
  strictTrustedOneProgressionOnly=g,noncontiguousNewCases=0,officialStockVerified=False)
with res.open('x') as h:json.dump(z,h,indent=2,sort_keys=True);h.write('\n')
print('ACTUAL',json.dumps(z,sort_keys=True),flush=True)
print('ACTUAL_SHA256',sha(res),flush=True)
print('RAW_TAIL',raw[-4500:],flush=True)
raise SystemExit(0 if g else 1)
