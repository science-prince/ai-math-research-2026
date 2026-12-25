"""Extend exactly verified local H2 ledger only after strict restored seventh receipt."""
from pathlib import Path
from hashlib import sha256
import argparse,json,re
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79';C=P/'h2-local-adaptive-core-v75'
P0='8b44bbdb1f3ae1b037609f5ed00912b8ee249091ea03da42e72b0e7b5d97e528'
A=argparse.ArgumentParser();A.add_argument('--actual-sha',required=True);args=A.parse_args()
assert re.fullmatch(r'[0-9a-f]{64}',args.actual_sha)
Seventh=args.actual_sha
Hard='77e052be0d1712bff55d14843b9c273ad2da7b819b83405a6b61a521cae527cd'
Core='799a1ad305586936c8249f3b3fb7b9a0d2131c30215d7798fcb7c1eca7bc523f'
Audit='df26b939ffd43327187b6b9d145b3034c4f35488a48fe513ad44417cfa7eb0d4'
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):assert sha(p)==h,p.name;return json.loads(p.read_bytes())
z=pin(P/'h2-verified-prefix-ledger-6304.actual.json',P0)
assert z['total']==6304 and z['range']==[4501,10804] and z['registeredH2Total']==27004
f=pin(D/'seventh-restored.local.actual.json',Seventh);c=pin(C/'core.restored.local.actual.json',Core);a=pin(P/'audit-restored-seventh-v79-inputs-v2.raw.log',Audit)
assert f['caseWindow']==[10805,11316] and f['newCases']==512 and f['trustedLocalOnly'] and f['exit']==0 and f['guard'] is None and not f['officialStockVerified']
assert f['previousLedgerSHA']==P0 and f['restoredCoreActualSHA']==Core and f['independentAuditSHA']==Audit
assert f['parsedAudits']=={'WiderH2Segment10805.covered':['propext','Classical.choice','Quot.sound']}
assert a['sourceSHA256']==f['source'][2]==sha(D/f['source'][0]) and sha(D/'seventh-restored.local.log')==f['rawSHA256']
assert c['reproducedPreviousArtifact'] and c['resultingArtifacts']==[f['verifiedCoreArtifact']]
for d,r in [(D,f['resultingArtifacts'][0]),(C,c['resultingArtifacts'][0])]:
    b=d/r[0];assert b.stat().st_size==r[1] and sha(b)==r[2]
e={'interval':f['caseWindow'],'count':f['newCases'],'source':'h2-cached-segments-v79/'+f['source'][0],
 'sourceSHA256':f['source'][2],'verificationKind':'strict local restored uniquely namespaced proof artifact against byte-reproduced dependency',
 'originalActualSHA256':Seventh,'logSHA256':f['rawSHA256'],'publicAuditName':next(iter(f['parsedAudits'])),
 'actualSeconds':f['elapsedSec'],'compiledArtifact':f['resultingArtifacts'][0],'verifiedCoreActualSHA256':Core,
 'verifiedCoreArtifact':f['verifiedCoreArtifact'],'independentArithmeticAuditSHA':Audit}
z['evidence'].append(e);z['priorLedgerSHA256']=P0;z['range'][1]=11316;z['total']=6816
i=4501
for e in z['evidence']:
    assert e['interval']==[i,i+e['count']-1];i+=e['count']
assert i==11317 and sum(e['count'] for e in z['evidence'])==6816
r=pin(D/'hard-n29204-row-v18.local.actual.json',Hard)
assert r['strictTrustedFullOriginalRow'] and r['caseWindow']==[29204,29204] and not r['officialStockVerified'] and r['exit']==0 and r['guard'] is None
assert f['disjointN29204ActualSHA']==Hard and f['separatelyVerifiedDisjointCases']==1 and f['verifiedUniqueCasesAfter']==6817
assert r['source'][2]==sha(D/r['source'][0]) and r['rawSHA256']==sha(D/'hard-n29204-row-v18.local.log')
for name,s,g in r['resultingArtifacts']:
    a1=D/name;assert not a1.is_symlink() and a1.stat().st_size==s and sha(a1)==g
z['disjointEvidence']=[{'interval':[29204,29204],'count':1,'proofName':'WiderHardRow29204V18.actualComparison','actualSHA256':Hard,
    'sourceSHA256':r['source'][2],'compiledArtifact':r['resultingArtifacts'][0]}]
z['verifiedUniqueCases']=6817
b=(json.dumps(z,sort_keys=True,indent=2)+'\n').encode()
(P/'h2-verified-prefix-ledger-6816.actual.json').open('xb').write(b)
print('VERIFIED_LEDGER',len(b),sha256(b).hexdigest())
