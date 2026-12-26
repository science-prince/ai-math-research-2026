"""Extend strict contiguous verified ledger, avoiding the included singleton double count."""
from pathlib import Path
from hashlib import sha256
import argparse,json,re
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
P0='db4dd49ac3b7c5ea31ea51f1bbcb8ac58d0571bfbc5a6a6a73757710d470707e'
V22='ecb239e91cd5d583118759b60155c936a216a73d4f6a007cc17e2a97a1b1e613'
CO='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
AU='49169f1729c1e43a8313a86d597deaf27429154e81256e9855f3aa72061d4c6d'
A=argparse.ArgumentParser();A.add_argument('--actual-sha',required=True);args=A.parse_args()
assert re.fullmatch(r'[0-9a-f]{64}',args.actual_sha)
V23=args.actual_sha
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):assert not p.is_symlink() and sha(p)==h,p.name;return json.loads(p.read_bytes())
z=pin(P/'h2-verified-prefix-ledger-6816.actual.json',P0)
assert z['total']==6816 and z['range']==[4501,11316] and z['registeredH2Total']==27004 and z['verifiedUniqueCases']==6817
assert len(z['disjointEvidence'])==1 and z['disjointEvidence'][0]['interval']==[29204,29204]
f=pin(D/'eighth-v23-modular.local.actual.json',V23);c=pin(C/'core.restored.local.actual.json',CO)
u=pin(D/'hard-n11570-row-v22.local.actual.json',V22);a=pin(P/'audit-restored-eighth-v79-inputs-v2.raw.log',AU)
assert f['caseWindow']==[11317,11828] and f['strictTrustedExactNextContiguous'] and f['exit']==0
assert f['guard'] is None and not f['diagnostics'] and not f['officialStockVerified']
assert f['priorPrefixLedgerSHA']==P0 and f['pinnedCoreActualSHA']==CO and f['arithmeticAuditSHA']==AU
assert f['newContiguousH2Cases']==512 and f['newUniqueH2Cases']==511 and f['verifiedContiguousAfter']==7328 and f['verifiedUniqueAfter']==7329
assert f['pinnedV22ActualSHA']==V22 and f['priorUniqueH2CasesIncluding11570']==6818 and u['strictTrustedExactFullOriginalRow']
assert u['caseIndex']==11570 and u['newDisjointH2Cases']==1 and u['exit']==0 and u['guard'] is None and not u['officialStockVerified']
assert f['parsedAudits']=={'WiderH2Segment11317ModularV23.covered':['propext','Classical.choice','Quot.sound']}
assert f['source'][2]==sha(D/f['source'][0]) and sha(D/'eighth-v23-modular.local.log')==f['rawSHA256']
assert a['range']==f['caseWindow'] and a['cases']==512 and a['priorLedgerSHA256']==P0
assert c['reproducedPreviousArtifact'] and c['resultingArtifacts']==[f['pinnedCoreArtifact']]
assert u['resultingArtifacts']==[f['pinnedV22Artifact']]
for d,r in [(D,f['resultingArtifacts'][0]),(C,c['resultingArtifacts'][0]),(D,u['resultingArtifacts'][0])]:
    b=d/r[0];assert not b.is_symlink() and b.stat().st_size==r[1] and sha(b)==r[2]
e={'interval':f['caseWindow'],'count':512,'uniqueIncrementAtTimeOfVerification':511,'source':'h2-cached-segments-v79/'+f['source'][0],
 'sourceSHA256':f['source'][2],'verificationKind':'strict local original interval, imported previously checked original n11570 packet',
 'originalActualSHA256':V23,'logSHA256':f['rawSHA256'],'publicAuditName':next(iter(f['parsedAudits'])),
 'actualSeconds':f['actualElapsedSec'],'compiledArtifact':f['resultingArtifacts'][0],'verifiedCoreActualSHA256':CO,
 'verifiedCoreArtifact':f['pinnedCoreArtifact'],'independentArithmeticAuditSHA':AU,
 'priorDisjointCaseNowIncluded':11570,'includedOriginalActualSHA256':V22,'includedOriginalArtifact':u['resultingArtifacts'][0]}
z['evidence'].append(e);z['priorLedgerSHA256']=P0;z['range'][1]=11828
z['total']=7328;z['verifiedUniqueCases']=7329
j=4501
for e in z['evidence']:
    assert e['interval']==[j,j+e['count']-1];j+=e['count']
assert j==11829 and sum(e['count'] for e in z['evidence'])==7328
assert len(z['disjointEvidence'])==1
b=(json.dumps(z,sort_keys=True,indent=2)+'\n').encode()
(P/'h2-verified-prefix-ledger-7328.actual.json').open('xb').write(b)
print('VERIFIED_LEDGER',len(b),sha256(b).hexdigest())
