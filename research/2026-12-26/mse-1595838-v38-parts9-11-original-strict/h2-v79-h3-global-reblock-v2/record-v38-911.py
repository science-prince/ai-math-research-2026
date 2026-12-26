"""Extend verified exact V38 prefix for those consecutive parts 9–11 which truly passed."""
from pathlib import Path
from hashlib import sha256
from argparse import ArgumentParser
import re,json
D=Path(__file__).resolve().parent; B=D.parent; C=D/'candidates'
L='4001b18f0f86b3d2e92abc46aaa3e02854ae9e9779419efb295a510c4ba85f03'
A='c64d44ba6154b88b47eef46ebe93f65dfea8675c62602740fa0aefdbb38654a6'
G='3ec4972c6e02e3281d7f2883f6940ec264fd289cdd1e8eb50b7e6477c33a48aa'
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h,b=None):
    assert p.is_file() and not p.is_symlink() and H(p)==h and (b is None or p.stat().st_size==b),p
    return p
ap=ArgumentParser();ap.add_argument('--new-receipt-sha',nargs='+',required=True);q=ap.parse_args()
assert 1<=len(q.new_receipt_sha)<=3 and all(re.fullmatch(r'[0-9a-f]{64}',s) for s in q.new_receipt_sha)
old=pin(D/'part8-split-v1/H2-STRICT-LEDGER-18276.actual.json',L); t=json.loads(old.read_bytes())
assert t['range']==[4501,22772] and t['total']==18272 and t['verifiedUniqueCases']==18276 and t['registeredH2Total']==27004
assert [x['interval'] for x in t['disjointEvidence']]==[[23869,23869],[29204,29204],[30428,30428],[31310,31310]] 
m=pin(C/'CANDIDATE-MANIFEST.json','d9440a247957e36e6a450e7cdb7f5e4156bea08d94b443e561dc5212c5902ed1');pl=json.loads(m.read_bytes())['plans']
pin(D/'guard-911.py',G)
h8='f4b49c37aa095a79d650822f8e5154eeb18111705cc40406032cdc4be2a2825f'
assert len(t['reblockJoinedEvidence'])==1 and t['reblockJoinedEvidence'][0]['count']==0 and t['reblockJoinedEvidence'][0]['originalActualSHA256']==h8
p8=pin(D/'part8-split-v1/WiderH2V38Part08Split.local.actual.json',h8);va=json.loads(p8.read_bytes())
assert va['strictModuleVerified'] and va['exit']==0 and not va['diagnostics'] and va['guard'] is None and va['range']==[22261,22772]
previous=[['8join',h8,va['range']]];end=22772;new=[]
for i,h in enumerate(q.new_receipt_sha,9):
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
assert t['total']==sum(x['count'] for x in t['evidence']) and t['verifiedUniqueCases']==18276+sum(x['count'] for x in new)
assert all(q0['interval'][0]>end for q0 in t['disjointEvidence'])
if len(new)==3:assert t['verifiedUniqueCases']==18564 and t['range'][1]==23060
out=D/f'H2-STRICT-LEDGER-{t["verifiedUniqueCases"]}.actual.json';out.open('x').write(json.dumps(t,sort_keys=True,indent=2)+'\n');print(out.name,H(out),t['range'],t['verifiedUniqueCases'])
