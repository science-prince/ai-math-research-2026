"""Read-only replay of contiguous coverage through the fourth V79 module."""
from hashlib import sha256
from pathlib import Path
import json,re
p=Path(__file__).resolve().parent;d=p/'h2-cached-segments-v79'
sha=lambda b:sha256(b).hexdigest()
def read(f,h):
    b=f.read_bytes();assert sha(b)==h, f.name;return b
prior_sha='f4f0e5b0d4e729b729786ee56483f563841edd5ae8ba2b8cb02a70ccfaf39055'
old=json.loads(read(p/'h2-verified-prefix-ledger-4768.actual.json',prior_sha))
assert old['range']==[4501,9268] and old['total']==4768 and old['registeredH2Total']==27004
act_sha='7c3849e0e55b95c802e9931a749fd51f4265c10b06178ba0a29d776e9b29d4a5'
a=json.loads(read(d/'fourth-next.local.actual.json',act_sha))
assert a['exit']==0 and a['guard'] is None and not a['diagnostics'] and a['strictCachedWindowClean']
assert a['previousLocalModuleActualSHA']=='0f4b2a1888648028389ae014dd88de05edef162bb970fe7867b8aca1d250d593'
assert a['successfulPriorCompositionActualSHA']=='8a0200fd0383977a5aeb85af4e6dca895f4f34dd5ae8353cd599157569d09341'
assert a['caseWindow']==[9269,9780] and a['previousKernelLedgerSHA']==prior_sha and a['previousKernelRange']==old['range']
assert a['actualPeakRSSKiB']<=a['capKiB']==4456448 and a['elapsedSec']<=180 and a['actualMinAvailableKiB']>=1572864 and a['startAvailableKiB']>=6291456
assert not a['fullRegisteredH2'] and a['trustedLocalOnly']
pin='f1eed047b9fcc4dd66dad522ab2e7478eaf06d804a2c92397d89118c34130d23'
m=json.loads(read(d/'MANIFEST.json',pin));fp=m['segments'][3];assert a['manifestSHA']==pin and fp['range']==a['caseWindow'] and fp['source']==a['source']
name,size,h=fp['source'];assert h=='533cdc696038f85198e54748e82570984b4dd2cca75a6a68467be9c13564a39c'
s=read(d/name,h);assert len(s)==size==14671
assert re.search(rb'^theorem covered : Claim 9269 9780 :=',s,re.M)
assert re.search(rb'^namespace WiderH2Segment9269$',s,re.M) and s.startswith(b'import WiderH2AdaptiveDevCore\n')
logSHA='d77cb09a3da516f2e17457d5034312bdd5510e91a9911c4fef9649de99a8eac0';raw=read(d/'fourth-next.local.log',logSHA)
assert len(raw)==a['rawBytes'] and a['rawSHA256']==logSHA
assert raw.decode()=="'WiderH2Segment9269.covered' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
assert a['parsedAudits']=={'WiderH2Segment9269.covered':['propext','Classical.choice','Quot.sound']}
assert a['resultingArtifacts']==[['WiderH2Segment9269.olean',834256,'426429ea8b7d613e71b927ac100deded715fc5bbc49e2ddca4a07216736f965a']]
assert a['trackedCoreActualSHA']=='0344b61d8e1fd839e9cb45f912841cddabb1cdf78b659af99ca20ef23a33ca5d'
assert a['trackedCoreArtifact']==['WiderH2AdaptiveDevCore.olean',6028464,'8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8']
A=json.loads(read(d/'audit-fourth-v79-inputs.raw.log','de793f5b1a4b52366d2a1751ce0633d6c8c14803e0ba5cb9efd89613374b1ab4'))
assert A['sourceSHA256']==h and A['range']==a['caseWindow'] and A['packedRoutes']==512 and len(A['markerChecks'])==8
ex={'interval':a['caseWindow'],'count':512,'source':d.name+'/'+name,'sourceSHA256':h,
    'verificationKind':'strict local exported uniquely namespaced proof module, trusted pinned reusable core',
    'compiledArtifact':a['resultingArtifacts'][0],'verifiedCoreActualSHA256':a['trackedCoreActualSHA'],
    'verifiedCoreArtifact':a['trackedCoreArtifact'],'publicAuditName':fp['audit'],'logSHA256':logSHA,
    'originalActualSHA256':act_sha,'actualSeconds':a['elapsedSec']}
rows=old['evidence']+[ex];last=4500;total=0
for q in rows:
    l,h=q['interval'];assert l==last+1 and q['count']==h-l+1
    total+=q['count'];last=h
assert last==9780 and total==5280
print(json.dumps({'range':[4501,last],'total':total,'registeredH2Total':27004,'priorLedgerSHA256':prior_sha,
    'scope':'contiguous aggregate of prior standalone and cached-core strict local intervals; no official H2 verdict',
    'evidence':rows},indent=2,sort_keys=True))
