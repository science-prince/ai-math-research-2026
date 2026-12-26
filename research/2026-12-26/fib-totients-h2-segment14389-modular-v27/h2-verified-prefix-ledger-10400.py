"""Extend strict contiguous verified ledger, avoiding the included singleton double count."""
from pathlib import Path
from hashlib import sha256
import argparse,json,re
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
P0='19fdaefcd280e80cf989925f337b28d3bf9a28b1212a3a139e78d4096bec68d2'
V26='5d44e5b295187cf543537847b6926ed1682f807a349d7f44b109b0d696b6f49a'
CO='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
AU='362490c32d3579f075066412e739ad8106145a828afb6588a6cffbe5ddef3784'
A=argparse.ArgumentParser();A.add_argument('--actual-sha',required=True);args=A.parse_args()
assert args.actual_sha=='7a26a3e8a8b33932a7038a5b4d0f5c1ffe1ae9187f1103a2e1a0d6316ce72ae8'
V27=args.actual_sha
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):assert not p.is_symlink() and sha(p)==h,p.name;return json.loads(p.read_bytes())
z=pin(P/'h2-verified-prefix-ledger-9888.actual.json',P0)
assert z['total']==9888 and z['range']==[4501,14388] and z['registeredH2Total']==27004 and z['verifiedUniqueCases']==9889
assert len(z['disjointEvidence'])==1 and z['disjointEvidence'][0]['interval']==[29204,29204]
f=pin(D/'fourteenth-v27-modular.local.actual.json',V27);c=pin(C/'core.restored.local.actual.json',CO)
u=pin(D/'hard-n14791-row-v26.local.actual.json',V26);a=pin(P/'audit-restored-fourteenth-v79-inputs-v2.raw.log',AU)
assert f['caseWindow']==[14389,14900] and f['strictTrustedExactNextContiguous'] and f['exit']==0
assert f['guard'] is None and not f['diagnostics'] and not f['officialStockVerified']
assert f['priorPrefixLedgerSHA']==P0 and f['pinnedCoreActualSHA']==CO and f['arithmeticAuditSHA']==AU
assert f['newContiguousH2Cases']==512 and f['newUniqueH2Cases']==511 and f['verifiedContiguousAfter']==10400 and f['verifiedUniqueAfter']==10401
assert f['pinnedV26ActualSHA']==V26 and f['priorUniqueH2CasesIncluding14791']==9890 and u['strictTrustedFullOriginalRow']
assert u['caseIndex']==14791 and u['noncontiguousNewCases']==1 and u['exit']==0 and u['guard'] is None and not u['officialStockVerified']
assert f['parsedAudits']=={'WiderH2Segment14389ModularV27.covered':['propext','Classical.choice','Quot.sound']}
assert f['source'][2]==sha(D/f['source'][0]) and sha(D/'fourteenth-v27-modular.local.log')==f['rawSHA256']
assert a['range']==f['caseWindow'] and a['cases']==512 and a['priorLedgerSHA256']==P0
assert c['reproducedPreviousArtifact'] and c['resultingArtifacts']==[f['pinnedCoreArtifact']]
assert u['resultingArtifacts']==[f['pinnedV26Artifact']]
for d,r in [(D,f['resultingArtifacts'][0]),(C,c['resultingArtifacts'][0]),(D,u['resultingArtifacts'][0])]:
    b=d/r[0];assert not b.is_symlink() and b.stat().st_size==r[1] and sha(b)==r[2]
e={'interval':f['caseWindow'],'count':512,'uniqueIncrementAtTimeOfVerification':511,'source':'h2-cached-segments-v79/'+f['source'][0],
 'sourceSHA256':f['source'][2],'verificationKind':'strict local original interval, imported previously checked original n14791 packet',
 'originalActualSHA256':V27,'logSHA256':f['rawSHA256'],'publicAuditName':next(iter(f['parsedAudits'])),
 'actualSeconds':f['actualElapsedSec'],'compiledArtifact':f['resultingArtifacts'][0],'verifiedCoreActualSHA256':CO,
 'verifiedCoreArtifact':f['pinnedCoreArtifact'],'independentArithmeticAuditSHA':AU,
 'priorDisjointCaseNowIncluded':14791,'includedOriginalActualSHA256':V26,'includedOriginalArtifact':u['resultingArtifacts'][0]}
z['evidence'].append(e);z['priorLedgerSHA256']=P0;z['range'][1]=14900
z['total']=10400;z['verifiedUniqueCases']=10401
j=4501
for e in z['evidence']:
    assert e['interval']==[j,j+e['count']-1];j+=e['count']
assert j==14901 and sum(e['count'] for e in z['evidence'])==10400
assert len(z['disjointEvidence'])==1 and z['disjointEvidence'][0]['interval']==[29204,29204]
assert u['referencePrefixLedgerSHA']==P0 and u['verifiedUniqueCasesAfter']==9890
assert z['verifiedUniqueCases']==z['total']+len(z['disjointEvidence'])
b=(json.dumps(z,sort_keys=True,indent=2)+'\n').encode()
(P/'h2-verified-prefix-ledger-10400.actual.json').open('xb').write(b)
print('VERIFIED_LEDGER',len(b),sha256(b).hexdigest())
