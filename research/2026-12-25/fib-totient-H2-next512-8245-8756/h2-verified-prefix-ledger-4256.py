"""Read-only replay of contiguous coverage through the second V79 module."""
from hashlib import sha256
from pathlib import Path
import json,re
p=Path(__file__).resolve().parent;d=p/'h2-cached-segments-v79'
sha=lambda b:sha256(b).hexdigest()
def read(f,h):
    b=f.read_bytes();assert sha(b)==h, f.name;return b
prior_sha='06a5cb4d5ca1a6606a7230d7f83663e95caa33fb17038a496004750869ab4a29'
old=json.loads(read(p/'h2-verified-prefix-ledger-3744.actual.json',prior_sha))
assert old['range']==[4501,8244] and old['total']==3744 and old['registeredH2Total']==27004
act_sha='7c27d560097314ef652b9486ff010df634e68801a080e2ec236492381e46cdad'
a=json.loads(read(d/'second-next.local.actual.json',act_sha))
assert a['exit']==0 and a['guard'] is None and not a['diagnostics'] and a['strictCachedWindowClean']
assert a['previousLocalModuleActualSHA']=='18f23bc029170c15d6a2607e9288fcfb614a3418cf31b74515664ba5dd987140'
assert a['caseWindow']==[8245,8756] and a['previousKernelLedgerSHA']==prior_sha and a['previousKernelRange']==old['range']
assert a['actualPeakRSSKiB']<=a['capKiB']==4456448 and a['elapsedSec']<=180 and a['actualMinAvailableKiB']>=1572864 and a['startAvailableKiB']>=6291456
assert not a['fullRegisteredH2'] and a['trustedLocalOnly']
pin='f1eed047b9fcc4dd66dad522ab2e7478eaf06d804a2c92397d89118c34130d23'
m=json.loads(read(d/'MANIFEST.json',pin));fp=m['segments'][1];assert a['manifestSHA']==pin and fp['range']==a['caseWindow'] and fp['source']==a['source']
name,size,h=fp['source'];assert h=='61ba403b74ff2aa09173528ebbcb0bd8127f99b84a39c6d2b703eb736c464a65'
s=read(d/name,h);assert len(s)==size==14348
assert re.search(rb'^theorem covered : Claim 8245 8756 :=',s,re.M)
assert re.search(rb'^namespace WiderH2Segment8245$',s,re.M) and s.startswith(b'import WiderH2AdaptiveDevCore\n')
logSHA='fc81ce056783cab1d3634a6fc3ffe2b2e660b09420539992b1a552285c070e35';raw=read(d/'second-next.local.log',logSHA)
assert len(raw)==a['rawBytes'] and a['rawSHA256']==logSHA
assert raw.decode()=="'WiderH2Segment8245.covered' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
assert a['parsedAudits']=={'WiderH2Segment8245.covered':['propext','Classical.choice','Quot.sound']}
assert a['resultingArtifacts']==[['WiderH2Segment8245.olean',741784,'1256353956587b6fdce126c44db382b4f38e42fa48657a4c58866545dfe0ee68']]
assert a['trackedCoreActualSHA']=='0344b61d8e1fd839e9cb45f912841cddabb1cdf78b659af99ca20ef23a33ca5d'
assert a['trackedCoreArtifact']==['WiderH2AdaptiveDevCore.olean',6028464,'8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8']
A=json.loads(read(d/'audit-next-v79-inputs-1.raw.log','82c2ba0b166be410e713f45f61bb6c3c638beaeb315064f0fe9b63b953b65a9b'))
assert A['sourceSHA256']==h and A['range']==a['caseWindow'] and A['packedRoutes']==512 and len(A['markerChecks'])==5
ex={'interval':a['caseWindow'],'count':512,'source':d.name+'/'+name,'sourceSHA256':h,
    'verificationKind':'strict local exported uniquely namespaced proof module, trusted pinned reusable core',
    'compiledArtifact':a['resultingArtifacts'][0],'verifiedCoreActualSHA256':a['trackedCoreActualSHA'],
    'verifiedCoreArtifact':a['trackedCoreArtifact'],'publicAuditName':fp['audit'],'logSHA256':logSHA,
    'originalActualSHA256':act_sha,'actualSeconds':a['elapsedSec']}
rows=old['evidence']+[ex];last=4500;total=0
for q in rows:
    l,h=q['interval'];assert l==last+1 and q['count']==h-l+1
    total+=q['count'];last=h
assert last==8756 and total==4256
print(json.dumps({'range':[4501,last],'total':total,'registeredH2Total':27004,'priorLedgerSHA256':prior_sha,
    'scope':'contiguous aggregate of prior standalone and cached-core strict local intervals; no official H2 verdict',
    'evidence':rows},indent=2,sort_keys=True))
