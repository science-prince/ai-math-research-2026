"""Extend exactly verified local H2 ledger only after strict restored sixth receipt."""
from pathlib import Path
from hashlib import sha256
import json
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
P0='8a02540359a23566af2c751d7bc927fd72ba371443891cb565fb02bdda61c5d8'
Sixth='62b8aa504c778f2645d8ccf533522ba9a5de7871266c7f3f5414c08a92daedd5'
Core='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
Audit='60981dd58695b34ad0e628fbe6828adb65ddae75768727659a79ff97bf02f687'
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):assert sha(p)==h,p.name;return json.loads(p.read_bytes())
z=pin(P/'h2-verified-prefix-ledger-5792.actual.json',P0)
assert z['total']==5792 and z['range']==[4501,10292] and z['registeredH2Total']==27004
f=pin(D/'sixth-restored.local.actual.json',Sixth);c=pin(C/'core.restored.local.actual.json',Core);a=pin(P/'audit-restored-sixth-v79-inputs-v2.raw.log',Audit)
assert f['caseWindow']==[10293,10804] and f['newCases']==512 and f['trustedLocalOnly'] and f['exit']==0 and f['guard'] is None and not f['officialStockVerified']
assert f['previousLedgerSHA']==P0 and f['restoredCoreActualSHA']==Core and f['independentAuditSHA']==Audit
assert f['parsedAudits']=={'WiderH2Segment10293.covered':['propext','Classical.choice','Quot.sound']}
assert a['sourceSHA256']==f['source'][2]==sha(D/f['source'][0]) and sha(D/'sixth-restored.local.log')==f['rawSHA256']
assert c['reproducedPreviousArtifact'] and c['resultingArtifacts']==[f['verifiedCoreArtifact']]
for d,r in [(D,f['resultingArtifacts'][0]),(C,c['resultingArtifacts'][0])]:
    b=d/r[0];assert b.stat().st_size==r[1] and sha(b)==r[2]
e={'interval':f['caseWindow'],'count':f['newCases'],'source':'h2-cached-segments-v79/'+f['source'][0],
 'sourceSHA256':f['source'][2],'verificationKind':'strict local restored uniquely namespaced proof artifact against byte-reproduced dependency',
 'originalActualSHA256':Sixth,'logSHA256':f['rawSHA256'],'publicAuditName':next(iter(f['parsedAudits'])),
 'actualSeconds':f['elapsedSec'],'compiledArtifact':f['resultingArtifacts'][0],'verifiedCoreActualSHA256':Core,
 'verifiedCoreArtifact':f['verifiedCoreArtifact'],'independentArithmeticAuditSHA':Audit}
z['evidence'].append(e);z['priorLedgerSHA256']=P0;z['range'][1]=10804;z['total']=6304
i=4501
for e in z['evidence']:
    assert e['interval']==[i,i+e['count']-1];i+=e['count']
assert i==10805 and sum(e['count'] for e in z['evidence'])==6304
b=(json.dumps(z,sort_keys=True,indent=2)+'\n').encode()
(P/'h2-verified-prefix-ledger-6304.actual.json').open('xb').write(b)
print('VERIFIED_LEDGER',len(b),sha256(b).hexdigest())
