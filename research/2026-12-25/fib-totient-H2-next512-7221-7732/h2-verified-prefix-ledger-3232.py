"""Rebuild the exact evidence ledger for 3232 contiguous cases; no compiler."""
from pathlib import Path
from hashlib import sha256
import json,re
p=Path(__file__).resolve().parent
d=p/'h2-local-adaptive-core-v75'
sha=lambda b:sha256(b).hexdigest()
def read(path,digest):
    y=path.read_bytes(); assert sha(y)==digest,path.name; return y
before_sha='e42e13ac6684d79585ef91ad6812fe29d2b551983a6917001c896f681a6d85ef'
before=json.loads(read(p/'h2-verified-prefix-ledger-2720.actual.json',before_sha))
assert before['range']==[4501,7220] and before['total']==2720 and before['registeredH2Total']==27004
actualsha='a360cb6bb121697c1409e34a9fa55dc82f2707db3a2f4f8fda7b79d24eb09fed'
actual=json.loads(read(d/'next.local.actual.json',actualsha))
assert actual['phase']=='next' and actual['previousKernelLedgerSHA']==before_sha and actual['previousKernelRange']==before['range']
assert actual['exit']==0 and actual['strictCachedWindowClean'] and actual['trustedLocalOnly'] and actual['guard'] is None
assert actual['fullRegisteredH2'] is False and not actual['diagnostics'] and actual['caseWindow']==[7221,7732]
core_sha='0344b61d8e1fd839e9cb45f912841cddabb1cdf78b659af99ca20ef23a33ca5d'
core=json.loads(read(d/'core.local.actual.json',core_sha))
assert actual['trackedCoreActualSHA']==core_sha and core['exit']==0 and core['trustedLocalOnly'] and core['resultingArtifacts']==actual['resultingArtifacts']
assert core['parsedAudits'] and all(set(x)<={'propext','Classical.choice','Quot.sound'} for x in core['parsedAudits'].values())
standalone_sha='36fd9afdeba1e7d5051b4dbe7dbec60b5f6e150e59b0e83752921d054264da69'
standalone=read(p/'h2-next512-adaptive-v74.draft.lean',standalone_sha)
assert len(standalone)==166175 and actual['standaloneSHA']==standalone_sha
fixture_sha='4d2ce4a281f1e7276d8aa0628f6bb0bb83047bf2cb4ba5feaabd92e256085499'
name='KnownOrNext_7221_7732.lean'; s=read(d/name,fixture_sha)
assert len(s)==13635 and actual['source']==[name,len(s),fixture_sha]
i=standalone.index(b'def rows0 : List Row := ['); j=standalone.index(b'namespace WiderH2VerifiedChunk',i)
k=standalone.index(b'def word7221 : Nat := ',j)
a,b=standalone[i:j],standalone[k:]
assert sha(a+b)=='567c9635b30a65538dbd56887c380036b7334935f96becd52100ba3549bfeecc'
assert s==b'import WiderH2AdaptiveDevCore\n\nnamespace WiderResidualBatch\nopen WiderResidualData\n\n'+a+b'namespace WiderH2WindowProd\n\n'+b
assert re.search(rb'theorem covered : Claim 7221 7732 :=',s)
log_sha='4f9e9d01cf3d97eabddb806aa01ef62fd70fd80da70979d50f74b041b23e3e8b'
log=read(d/'next.local.log',log_sha); audit='WiderH2WindowProd.covered'
assert log.decode()==f"'{audit}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
assert actual['parsedAudits']=={audit:['propext','Classical.choice','Quot.sound']} and actual['rawSHA256']==log_sha and actual['rawBytes']==len(log)
assert actual['actualPeakRSSKiB']<=actual['capKiB'] and actual['actualMinAvailableKiB']>=1572864 and actual['startAvailableKiB']>=6291456 and actual['elapsedSec']<=180
extra={'interval':actual['caseWindow'],'count':512,'source':d.name+'/'+name,'sourceSHA256':fixture_sha,
       'canonicalStandaloneSource':'h2-next512-adaptive-v74.draft.lean','canonicalStandaloneSHA256':standalone_sha,
       'verificationKind':'strict local, verified reusable Lean core/fixture import; canonical standalone not rerun',
       'verifiedCoreActualSHA256':core_sha,'verifiedCoreArtifact':core['resultingArtifacts'][0],
       'publicAuditName':audit,'logSHA256':log_sha,'originalActualSHA256':actualsha,'actualSeconds':actual['elapsedSec']}
evidence=before['evidence']+[extra];end=4500;count=0
for x in evidence:
    l,h=x['interval']; assert end+1==l and x['count']==h-l+1
    count+=x['count'];end=h
assert end==7732 and count==3232
print(json.dumps({'range':[4501,end],'total':count,'registeredH2Total':27004,
    'scope':'aggregate of 8 standalone strict Lean interval results plus 1 exact cached-core strict Lean interval result; not whole H2 or official stock',
    'priorLedgerSHA256':before_sha,'evidence':evidence},indent=2,sort_keys=True))
