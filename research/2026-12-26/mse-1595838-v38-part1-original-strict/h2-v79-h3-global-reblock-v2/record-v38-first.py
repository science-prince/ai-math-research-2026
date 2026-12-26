"""Append V38 Part 1 only after exact real strict proof receipt and artifact validation."""
from pathlib import Path
from hashlib import sha256
from argparse import ArgumentParser
import re,json
D=Path(__file__).resolve().parent; B=D.parent; C=D/'candidates'; N='WiderH2V38Part01'; L='37635cc4d31cd221c41a442a1aaed38eea1f2d56bee606e84fe8fe97b14fa8cc'
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h,b=None):
    assert p.is_file() and not p.is_symlink() and H(p)==h and (b is None or p.stat().st_size==b),p
    return p
ap=ArgumentParser(); ap.add_argument('--receipt-sha',required=True); a=ap.parse_args(); assert re.fullmatch(r'[0-9a-f]{64}',a.receipt_sha)
p=pin(C/(N+'.local.actual.json'),a.receipt_sha); r=json.loads(p.read_bytes()); m=pin(C/'CANDIDATE-MANIFEST.json','d9440a247957e36e6a450e7cdb7f5e4156bea08d94b443e561dc5212c5902ed1')
expected=json.loads(m.read_bytes())['plans'][0]
assert r['strictOriginalSubwindowVerified'] and not r['officialStockVerified'] and r['exit']==0 and r['guard'] is None and not r['diagnostics']
assert r['range']==expected['interval']==[20021,20404] and r['newComparisonCases']==384 and r['part']==expected['part']==1
assert set(r['parsedAudits'])=={expected['expectedAudit']} and all(set(x)<={'propext','Classical.choice','Quot.sound'} for x in r['parsedAudits'].values())
assert r['candidateManifestSHA']==H(m) and r['source']==expected['source'] and r['priorLedgerSHA']==L
assert r['requiredStartAvailableKiB']==6291456 and r['startAvailableKiB']>=6291456 and r['maxRSSKiB']==4456448 and 0<r['peakRSSKiB']<=4456448
assert r['minAvailableKiB']>=1572864 and 0<r['wallSec']<180
s=r['source'];src=pin(C/s[0],s[2],s[1]); raw=pin(C/(N+'.local.log'),r['rawSHA256'],r['rawBytes']); name,n,h=r['resultingArtifacts'][0];pin(C/name,h,n)
old=pin(B/'h2-cached-segment19509-v37-split/H2-STRICT-LEDGER-15524.actual.json',L); t=json.loads(old.read_bytes()); assert t['range']==[4501,20020] and t['total']==15520 and t['verifiedUniqueCases']==15524 and t['registeredH2Total']==27004
assert [x['interval'] for x in t['disjointEvidence']]==[[23869,23869],[29204,29204],[30428,30428],[31310,31310]]
e=dict(interval=r['range'],count=r['newComparisonCases'],source=str(src.relative_to(B)),sourceSHA256=H(src),originalActualSHA256=H(p),logSHA256=H(raw),compiledArtifact=[name,n,h],
    publicAuditName=expected['expectedAudit'],actualSeconds=r['wallSec'],verificationKind='strict exact local H3 reblocking proof with unchanged V79 data',reblockManifestSHA=H(m),part=1)
t['evidence'].append(e); t['priorLedgerSHA256']=L; t['range'][1]=r['range'][1]; t['total']+=384; t['verifiedUniqueCases']+=384
assert t['total']==sum(x['count'] for x in t['evidence'])==15904 and t['verifiedUniqueCases']==15908
out=D/'H2-STRICT-LEDGER-15908.actual.json';out.open('x').write(json.dumps(t,sort_keys=True,indent=2)+'\n');print(H(out),t['range'],t['verifiedUniqueCases'])
