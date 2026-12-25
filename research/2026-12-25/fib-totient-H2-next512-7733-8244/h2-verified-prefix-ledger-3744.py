"""Read-only replay of contiguous coverage through the first V79 module."""
from hashlib import sha256
from pathlib import Path
import json,re
p=Path(__file__).resolve().parent;d=p/'h2-cached-segments-v79'
sha=lambda b:sha256(b).hexdigest()
def read(f,h):
    b=f.read_bytes();assert sha(b)==h, f.name;return b
prior_sha='fef3c57ca5057241a98cadd6f2687adc10bc9e275f13d77e6322c4b963894048'
old=json.loads(read(p/'h2-verified-prefix-ledger-3232.actual.json',prior_sha))
assert old['range']==[4501,7732] and old['total']==3232 and old['registeredH2Total']==27004
act_sha='18f23bc029170c15d6a2607e9288fcfb614a3418cf31b74515664ba5dd987140'
a=json.loads(read(d/'next.local.actual.json',act_sha))
assert a['exit']==0 and a['guard'] is None and not a['diagnostics'] and a['strictCachedWindowClean']
assert a['caseWindow']==[7733,8244] and a['previousKernelLedgerSHA']==prior_sha and a['previousKernelRange']==old['range']
assert a['actualPeakRSSKiB']<=a['capKiB']==4456448 and a['elapsedSec']<=180 and a['actualMinAvailableKiB']>=1572864 and a['startAvailableKiB']>=6291456
assert not a['fullRegisteredH2'] and a['trustedLocalOnly']
pin='f1eed047b9fcc4dd66dad522ab2e7478eaf06d804a2c92397d89118c34130d23'
m=json.loads(read(d/'MANIFEST.json',pin));fp=m['segments'][0];assert a['manifestSHA']==pin and fp['range']==a['caseWindow'] and fp['source']==a['source']
name,size,h=fp['source'];assert h=='71824d650c38380d2044a25e0667fbe9001d7cbf5e8f5099ccbccf48738979d6'
s=read(d/name,h);assert len(s)==size==13716
assert re.search(rb'^theorem covered : Claim 7733 8244 :=',s,re.M)
assert re.search(rb'^namespace WiderH2Segment7733$',s,re.M) and s.startswith(b'import WiderH2AdaptiveDevCore\n')
logSHA='dc05c136cb9de1ed15206c758db5afcf2a3346649fed71c312bea76643c55406';raw=read(d/'next.local.log',logSHA)
assert len(raw)==a['rawBytes'] and a['rawSHA256']==logSHA
assert raw.decode()=="'WiderH2Segment7733.covered' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
assert a['parsedAudits']=={'WiderH2Segment7733.covered':['propext','Classical.choice','Quot.sound']}
assert a['resultingArtifacts']==[['WiderH2Segment7733.olean',812536,'82ae0647604b1509f43a397e79055f3344a2d640f7e72b50d4269cee683a0ac8']]
assert a['trackedCoreActualSHA']=='0344b61d8e1fd839e9cb45f912841cddabb1cdf78b659af99ca20ef23a33ca5d'
assert a['trackedCoreArtifact']==['WiderH2AdaptiveDevCore.olean',6028464,'8815f00ef2f774aae164fbc10ede7d30c2e33a2c410a9edd4827e6bc90bc65d8']
A=json.loads(read(d/'audit-first-inputs.raw.log','300111d81d85cee0973233908d059fe7a91512c7c79b4d68d4ca9f53dbc97895'))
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
assert last==8244 and total==3744
print(json.dumps({'range':[4501,last],'total':total,'registeredH2Total':27004,'priorLedgerSHA256':prior_sha,
    'scope':'contiguous aggregate of prior standalone and cached-core strict local intervals; no official H2 verdict',
    'evidence':rows},indent=2,sort_keys=True))
