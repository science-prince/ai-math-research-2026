"""Extend verified exact V38 prefix for those consecutive parts2–4 which truly passed."""
from pathlib import Path
from hashlib import sha256
from argparse import ArgumentParser
import re,json
D=Path(__file__).resolve().parent; B=D.parent; C=D/'candidates'
L='6bd3c2d5a0e52b6d14df8a283decf5e32e8392db2107a5271af1c3a56fba6ea6'
A='c64d44ba6154b88b47eef46ebe93f65dfea8675c62602740fa0aefdbb38654a6'
G='c72b520d2bffbb03a0cee793c80eccab462dd1ac9530538eb799c32174543824'
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h,b=None):
    assert p.is_file() and not p.is_symlink() and H(p)==h and (b is None or p.stat().st_size==b),p
    return p
ap=ArgumentParser();ap.add_argument('--new-receipt-sha',nargs='+',required=True);q=ap.parse_args()
assert 1<=len(q.new_receipt_sha)<=3 and all(re.fullmatch(r'[0-9a-f]{64}',s) for s in q.new_receipt_sha)
old=pin(D/'H2-STRICT-LEDGER-15908.actual.json',L); t=json.loads(old.read_bytes())
assert t['range']==[4501,20404] and t['total']==15904 and t['verifiedUniqueCases']==15908 and t['registeredH2Total']==27004
assert [x['interval'] for x in t['disjointEvidence']]==[[23869,23869],[29204,29204],[30428,30428],[31310,31310]] and t['evidence'][-1]['originalActualSHA256']==A
m=pin(C/'CANDIDATE-MANIFEST.json','d9440a247957e36e6a450e7cdb7f5e4156bea08d94b443e561dc5212c5902ed1');pl=json.loads(m.read_bytes())['plans']
pin(D/'guard-234.py',G); wa=j=json.loads(pin(C/'WiderH2V38Part01.local.actual.json',A).read_bytes()); assert wa['range']==[20021,20404] and wa['strictOriginalSubwindowVerified'] and wa['exit']==0 and wa['guard'] is None
previous=[[1,A,wa['range']]];end=20404;new=[]
for i,h in enumerate(q.new_receipt_sha,2):
    n=f'WiderH2V38Part{i:02d}';base=pl[i-1]; p=pin(C/(n+'.local.actual.json'),h);r=json.loads(p.read_bytes())
    assert r['part']==i==base['part'] and r['range']==base['interval'] and r['range'][0]==end+1 and r['newComparisonCases']==r['range'][1]-end
    assert r['strictOriginalSubwindowVerified'] and not r['officialStockVerified'] and r['exit']==0 and r['guard'] is None and not r['diagnostics']
    assert set(r['parsedAudits'])=={base['expectedAudit']} and all(set(x)<={'propext','Classical.choice','Quot.sound'} for x in r['parsedAudits'].values())
    assert r['candidateManifestSHA']==H(m) and r['source']==base['source'] and r['priorLedgerSHA']==L and r['digestOfGuardScript']==G and r['previousV38Evidence']==previous
    assert r['requiredStartAvailableKiB']==6291456 and r['startAvailableKiB']>=6291456 and r['maxRSSKiB']==4456448 and 0<r['peakRSSKiB']<=4456448
    assert r['minAvailableKiB']>=1572864 and 0<r['wallSec']<180
    sn,sz,sh=r['source'];src=pin(C/sn,sh,sz);raw=pin(C/(n+'.local.log'),r['rawSHA256'],r['rawBytes'])
    bn,bs,bh=r['resultingArtifacts'][0];pin(C/bn,bh,bs)
    new.append(dict(interval=r['range'],count=r['newComparisonCases'],source=str(src.relative_to(B)),sourceSHA256=H(src),originalActualSHA256=H(p),logSHA256=H(raw),
         compiledArtifact=[bn,bs,bh],publicAuditName=base['expectedAudit'],actualSeconds=r['wallSec'],verificationKind='strict exact local H3 reblocking proof with unchanged V79 data',
         reblockManifestSHA=H(m),part=i))
    end=r['range'][1];previous.append([i,H(p),r['range']])
t['evidence'].extend(new); t['priorLedgerSHA256']=L;t['range'][1]=end;t['total']=end-4500;t['verifiedUniqueCases']=t['total']+4
assert t['total']==sum(x['count'] for x in t['evidence']) and t['verifiedUniqueCases']==15908+sum(x['count'] for x in new)
assert all(q0['interval'][0]>end for q0 in t['disjointEvidence'])
if len(new)==3:assert t['verifiedUniqueCases']==16740 and t['range'][1]==21236
out=D/f'H2-STRICT-LEDGER-{t["verifiedUniqueCases"]}.actual.json';out.open('x').write(json.dumps(t,sort_keys=True,indent=2)+'\n');print(out.name,H(out),t['range'],t['verifiedUniqueCases'])
