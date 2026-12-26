"""Extend strict contiguous prefix from the exact fifteenth result and keep one disjoint proof."""
from pathlib import Path
from hashlib import sha256
import json
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
P0='cf69e66971fa748dd5c11088d298ac03500536f120b5d88ff1087c24f1fb9893'
FIFTEENTH='1de675b06eb48ae0eb3540d6a932d83e8a781cb62a1ef5aca5398681ff548aec'
CORE='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
AUDIT='f8cf85af50cd3fff8e90a6b0e8293ff23b2302bde896d6b0f389b71d699df2a5'
HARD='77e052be0d1712bff55d14843b9c273ad2da7b819b83405a6b61a521cae527cd'
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):assert not p.is_symlink() and sha(p)==h,p.name;return json.loads(p.read_bytes())
z=pin(P/'h2-verified-prefix-ledger-10400.actual.json',P0)
assert z['total']==10400 and z['range']==[4501,14900] and z['registeredH2Total']==27004 and z['verifiedUniqueCases']==10401
assert len(z['disjointEvidence'])==1 and z['disjointEvidence'][0]['interval']==[29204,29204] and z['disjointEvidence'][0]['actualSHA256']==HARD
f=pin(D/'fifteenth-restored.local.actual.json',FIFTEENTH);c=pin(C/'core.restored.local.actual.json',CORE)
a=pin(P/'audit-restored-fifteenth-v79-inputs-v2.raw.log',AUDIT)
assert f['caseWindow']==[14901,15412] and f['trustedLocalOnly'] and f['exit']==0
assert f['guard'] is None and not f['diagnostics'] and not f['officialStockVerified']
assert f['previousLedgerSHA']==P0 and f['restoredCoreActualSHA']==CORE and f['independentAuditSHA']==AUDIT
assert f['newCases']==512 and f['verifiedStrictCasesBefore']==10400 and f['verifiedUniqueCasesAfter']==10913
assert f['disjointN29204ActualSHA']==HARD and f['separatelyVerifiedDisjointCases']==1
assert f['parsedAudits']=={'WiderH2Segment14901.covered':['propext','Classical.choice','Quot.sound']}
assert f['source'][2]==sha(D/f['source'][0]) and sha(D/'fifteenth-restored.local.log')==f['rawSHA256']
assert a['range']==f['caseWindow'] and a['cases']==512 and a['priorLedgerSHA256']==P0 and a['sourceSHA256']==f['source'][2]
assert c['reproducedPreviousArtifact'] and c['resultingArtifacts']==[f['verifiedCoreArtifact']]
h=pin(D/'hard-n29204-row-v18.local.actual.json',HARD);assert h['strictTrustedFullOriginalRow'] and h['caseWindow']==[29204,29204]
for d,r in [(D,f['resultingArtifacts'][0]),(C,c['resultingArtifacts'][0]),(D,h['resultingArtifacts'][0])]:
    b=d/r[0];assert not b.is_symlink() and b.stat().st_size==r[1] and sha(b)==r[2]
e={'interval':f['caseWindow'],'count':512,'source':'h2-cached-segments-v79/'+f['source'][0],
 'sourceSHA256':f['source'][2],'verificationKind':'strict local window against the exact byte-reproduced core',
 'originalActualSHA256':FIFTEENTH,'logSHA256':f['rawSHA256'],'publicAuditName':next(iter(f['parsedAudits'])),
 'actualSeconds':f['elapsedSec'],'compiledArtifact':f['resultingArtifacts'][0],'verifiedCoreActualSHA256':CORE,
 'verifiedCoreArtifact':f['verifiedCoreArtifact'],'independentArithmeticAuditSHA':AUDIT}
z['evidence'].append(e);z['priorLedgerSHA256']=P0;z['range'][1]=15412
z['total']=10912;z['verifiedUniqueCases']=10913
j=4501
for e in z['evidence']:
    assert e['interval']==[j,j+e['count']-1];j+=e['count']
assert j==15413 and sum(e['count'] for e in z['evidence'])==10912
b=(json.dumps(z,sort_keys=True,indent=2)+'\n').encode()
(P/'h2-verified-prefix-ledger-10912.actual.json').open('xb').write(b)
print('VERIFIED_LEDGER',len(b),sha256(b).hexdigest())
