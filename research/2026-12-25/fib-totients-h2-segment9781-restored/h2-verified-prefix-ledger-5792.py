"""Extend exactly verified local H2 ledger only after strict restored fifth receipt."""
from pathlib import Path
from hashlib import sha256
import json
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
P0='3c7fdd78149c390c426a9a0b2a54fd65519f5df49ff0ccc16de6f8ba770ff35f'
Fifth='ca32dc72d5359dcd1772d6c6728692ea2e007d6f9f43bb519bb0f727e5ed5317'
Core='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
Audit='1003411d97f80b050b9e054fdc33e29cd35b3f78dd2be4b722501dbfbc588c29'
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):assert sha(p)==h,p.name;return json.loads(p.read_bytes())
z=pin(P/'h2-verified-prefix-ledger-5280.actual.json',P0)
assert z['total']==5280 and z['range']==[4501,9780] and z['registeredH2Total']==27004
f=pin(D/'fifth-restored.local.actual.json',Fifth);c=pin(C/'core.restored.local.actual.json',Core);a=pin(P/'audit-restored-fifth-v79-inputs-v1.raw.log',Audit)
assert f['caseWindow']==[9781,10292] and f['newCases']==512 and f['trustedLocalOnly'] and f['exit']==0 and f['guard'] is None and not f['officialStockVerified']
assert f['previousLedgerSHA']==P0 and f['restoredCoreActualSHA']==Core and f['independentAuditSHA']==Audit
assert f['parsedAudits']=={'WiderH2Segment9781.covered':['propext','Classical.choice','Quot.sound']}
assert a['sourceSHA256']==f['source'][2]==sha(D/f['source'][0]) and sha(D/'fifth-restored.local.log')==f['rawSHA256']
assert c['reproducedPreviousArtifact'] and c['resultingArtifacts']==[f['verifiedCoreArtifact']]
for d,r in [(D,f['resultingArtifacts'][0]),(C,c['resultingArtifacts'][0])]:
    b=d/r[0];assert b.stat().st_size==r[1] and sha(b)==r[2]
e={'interval':f['caseWindow'],'count':f['newCases'],'source':'h2-cached-segments-v79/'+f['source'][0],
 'sourceSHA256':f['source'][2],'verificationKind':'strict local restored uniquely namespaced proof artifact against byte-reproduced dependency',
 'originalActualSHA256':Fifth,'logSHA256':f['rawSHA256'],'publicAuditName':next(iter(f['parsedAudits'])),
 'actualSeconds':f['elapsedSec'],'compiledArtifact':f['resultingArtifacts'][0],'verifiedCoreActualSHA256':Core,
 'verifiedCoreArtifact':f['verifiedCoreArtifact'],'independentArithmeticAuditSHA':Audit}
z['evidence'].append(e);z['priorLedgerSHA256']=P0;z['range'][1]=10292;z['total']=5792
i=4501
for e in z['evidence']:
    assert e['interval']==[i,i+e['count']-1];i+=e['count']
assert i==10293 and sum(e['count'] for e in z['evidence'])==5792
b=(json.dumps(z,sort_keys=True,indent=2)+'\n').encode()
(P/'h2-verified-prefix-ledger-5792.actual.json').open('xb').write(b)
print('VERIFIED_LEDGER',len(b),sha256(b).hexdigest())
