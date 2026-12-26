"""Read-only replay of contiguous coverage through the third V79 module."""
from hashlib import sha256
from pathlib import Path
import json,re
p=Path(__file__).resolve().parent;d=p/'h2-cached-segments-v79'
sha=lambda b:sha256(b).hexdigest()
def read(f,h):
    b=f.read_bytes();assert sha(b)==h, f.name;return b
prior_sha='a7d2a1981b6ad65892813185b20588944b1aeea7d126863aca20ee44afd4eab6'
old=json.loads(read(p/'h2-verified-prefix-ledger-4256.actual.json',prior_sha))
assert old['range']==[4501,8756] and old['total']==4256 and old['registeredH2Total']==27004
act_sha='0f4b2a1888648028389ae014dd88de05edef162bb970fe7867b8aca1d250d593'
a=json.loads(read(d/'third-next.local.actual.json',act_sha))
assert a['exit']==0 and a['guard'] is None and not a['diagnostics'] and a['strictCachedWindowClean']
assert a['previousLocalModuleActualSHA']=='7c27d560097314ef652b9486ff010df634e68801a080e2ec236492381e46cdad'
assert a['caseWindow']==[8757,9268] and a['previousKernelLedgerSHA']==prior_sha and a['previousKernelRange']==old['range']
assert a['actualPeakRSSKiB']<=a['capKiB']==4456448 and a['elapsedSec']<=180 and a['actualMinAvailableKiB']>=1572864 and a['startAvailableKiB']>=6291456
assert not a['fullRegisteredH2'] and a['trustedLocalOnly']
pin='f1eed047b9fcc4dd66dad522ab2e7478eaf06d804a2c92397d89118c34130d23'
m=json.loads(read(d/'MANIFEST.json',pin));fp=m['segments'][2];assert a['manifestSHA']==pin and fp['range']==a['caseWindow'] and fp['source']==a['source']
name,size,h=fp['source'];assert h=='67ff00ec2e5b03bd097047298216379d8d49b3c241f14b36390625f845cceee5'
s=read(d/name,h);assert len(s)==size==12495
assert re.search(rb'^theorem covered : Claim 8757 9268 :=',s,re.M)
assert re.search(rb'^namespace WiderH2Segment8757$',s,re.M) and s.startswith(b'import WiderH2AdaptiveDevCore\n')
logSHA='20932252d00f97889c7110fcef38f1feff65bfa7cc4585b1ee589829d3650975';raw=read(d/'third-next.local.log',logSHA)
assert len(raw)==a['rawBytes'] and a['rawSHA256']==logSHA
assert raw.decode()=="'WiderH2Segment8757.covered' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
assert a['parsedAudits']=={'WiderH2Segment8757.covered':['propext','Classical.choice','Quot.sound']}
assert a['resultingArtifacts']==[['WiderH2Segment8757.olean',735568,'baa1fc3ae66fcdfe3d14225976695b6d46f7f9596738de9376357586d863ff4a']]
assert a['trackedCoreActualSHA']=='0344b61d8e1fd839e9cb45f912841cddabb1cdf78b659af99ca20ef23a33ca5d'
assert a['trackedCoreArtifact']==['WiderH2AdaptiveDevCore.olean',6028464,'8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8']
A=json.loads(read(d/'audit-next-v79-inputs-2.raw.log','7397d760dc001bea4e9d1752843e7ea99c02b7427592ffd48a4d2b6b0c10a6ae'))
assert A['sourceSHA256']==h and A['range']==a['caseWindow'] and A['packedRoutes']==512 and len(A['markerChecks'])==4
ex={'interval':a['caseWindow'],'count':512,'source':d.name+'/'+name,'sourceSHA256':h,
    'verificationKind':'strict local exported uniquely namespaced proof module, trusted pinned reusable core',
    'compiledArtifact':a['resultingArtifacts'][0],'verifiedCoreActualSHA256':a['trackedCoreActualSHA'],
    'verifiedCoreArtifact':a['trackedCoreArtifact'],'publicAuditName':fp['audit'],'logSHA256':logSHA,
    'originalActualSHA256':act_sha,'actualSeconds':a['elapsedSec']}
rows=old['evidence']+[ex];last=4500;total=0
for q in rows:
    l,h=q['interval'];assert l==last+1 and q['count']==h-l+1
    total+=q['count'];last=h
assert last==9268 and total==4768
print(json.dumps({'range':[4501,last],'total':total,'registeredH2Total':27004,'priorLedgerSHA256':prior_sha,
    'scope':'contiguous aggregate of prior standalone and cached-core strict local intervals; no official H2 verdict',
    'evidence':rows},indent=2,sort_keys=True))
