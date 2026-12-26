"""Extend strict contiguous verified ledger, avoiding the included singleton double count."""
from pathlib import Path
from hashlib import sha256
import argparse,json,re
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
P0='a463ce57e74d7001eb0d46b0e876ffa799cfcc8657218027933ef2db40b375e8'
V24='bce990ff667548b873ad0dd1748e7a953db5aff4faa9846adc4c1b805f7c7cc1'
CO='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
AU='d21724c876eea54fb32f0c692568f60766db168724f73a7e466e410ab938f8a1'
A=argparse.ArgumentParser();A.add_argument('--actual-sha',required=True);args=A.parse_args()
assert args.actual_sha=='4930922cbacfea3b4b8837350167c817f5687bdc1956138fd16fc74d5ddeca9d'
V25=args.actual_sha
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):assert not p.is_symlink() and sha(p)==h,p.name;return json.loads(p.read_bytes())
z=pin(P/'h2-verified-prefix-ledger-9376.actual.json',P0)
assert z['total']==9376 and z['range']==[4501,13876] and z['registeredH2Total']==27004 and z['verifiedUniqueCases']==9377
assert len(z['disjointEvidence'])==1 and z['disjointEvidence'][0]['interval']==[29204,29204]
f=pin(D/'thirteenth-v25-modular.local.actual.json',V25);c=pin(C/'core.restored.local.actual.json',CO)
u=pin(D/'hard-n14209-row-v24.local.actual.json',V24);a=pin(P/'audit-restored-thirteenth-v79-inputs-v2.raw.log',AU)
assert f['caseWindow']==[13877,14388] and f['strictTrustedExactNextContiguous'] and f['exit']==0
assert f['guard'] is None and not f['diagnostics'] and not f['officialStockVerified']
assert f['priorPrefixLedgerSHA']==P0 and f['pinnedCoreActualSHA']==CO and f['arithmeticAuditSHA']==AU
assert f['newContiguousH2Cases']==512 and f['newUniqueH2Cases']==511 and f['verifiedContiguousAfter']==9888 and f['verifiedUniqueAfter']==9889
assert f['pinnedV24ActualSHA']==V24 and f['priorUniqueH2CasesIncluding14209']==9378 and u['strictTrustedFullOriginalRow']
assert u['caseIndex']==14209 and u['noncontiguousNewCases']==1 and u['exit']==0 and u['guard'] is None and not u['officialStockVerified']
assert f['parsedAudits']=={'WiderH2Segment13877ModularV25.covered':['propext','Classical.choice','Quot.sound']}
assert f['source'][2]==sha(D/f['source'][0]) and sha(D/'thirteenth-v25-modular.local.log')==f['rawSHA256']
assert a['range']==f['caseWindow'] and a['cases']==512 and a['priorLedgerSHA256']==P0
assert c['reproducedPreviousArtifact'] and c['resultingArtifacts']==[f['pinnedCoreArtifact']]
assert u['resultingArtifacts']==[f['pinnedV24Artifact']]
for d,r in [(D,f['resultingArtifacts'][0]),(C,c['resultingArtifacts'][0]),(D,u['resultingArtifacts'][0])]:
    b=d/r[0];assert not b.is_symlink() and b.stat().st_size==r[1] and sha(b)==r[2]
e={'interval':f['caseWindow'],'count':512,'uniqueIncrementAtTimeOfVerification':511,'source':'h2-cached-segments-v79/'+f['source'][0],
 'sourceSHA256':f['source'][2],'verificationKind':'strict local original interval, imported previously checked original n14209 packet',
 'originalActualSHA256':V25,'logSHA256':f['rawSHA256'],'publicAuditName':next(iter(f['parsedAudits'])),
 'actualSeconds':f['actualElapsedSec'],'compiledArtifact':f['resultingArtifacts'][0],'verifiedCoreActualSHA256':CO,
 'verifiedCoreArtifact':f['pinnedCoreArtifact'],'independentArithmeticAuditSHA':AU,
 'priorDisjointCaseNowIncluded':14209,'includedOriginalActualSHA256':V24,'includedOriginalArtifact':u['resultingArtifacts'][0]}
z['evidence'].append(e);z['priorLedgerSHA256']=P0;z['range'][1]=14388
z['total']=9888;z['verifiedUniqueCases']=9889
j=4501
for e in z['evidence']:
    assert e['interval']==[j,j+e['count']-1];j+=e['count']
assert j==14389 and sum(e['count'] for e in z['evidence'])==9888
assert len(z['disjointEvidence'])==1 and z['disjointEvidence'][0]['interval']==[29204,29204]
assert u['referencePrefixLedgerSHA']==P0 and u['verifiedUniqueCasesAfter']==9378
assert z['verifiedUniqueCases']==z['total']+len(z['disjointEvidence'])
b=(json.dumps(z,sort_keys=True,indent=2)+'\n').encode()
(P/'h2-verified-prefix-ledger-9888.actual.json').open('xb').write(b)
print('VERIFIED_LEDGER',len(b),sha256(b).hexdigest())
