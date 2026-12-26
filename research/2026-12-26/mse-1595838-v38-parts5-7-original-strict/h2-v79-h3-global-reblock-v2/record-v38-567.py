"""Extend verified exact V38 prefix for those consecutive parts 5–7 which truly passed."""
from pathlib import Path
from hashlib import sha256
from argparse import ArgumentParser
import re,json
D=Path(__file__).resolve().parent; B=D.parent; C=D/'candidates'
L='63e8297ca77c2fa9a6f06cbdfcb6fd4f26988ee99c1ed44ffed3863aed58d0e1'
A='c64d44ba6154b88b47eef46ebe93f65dfea8675c62602740fa0aefdbb38654a6'
G='a548b1c30fc07274d8c63fe4127b32196b756143b731f4757bb395800bdb7627'
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h,b=None):
    assert p.is_file() and not p.is_symlink() and H(p)==h and (b is None or p.stat().st_size==b),p
    return p
ap=ArgumentParser();ap.add_argument('--new-receipt-sha',nargs='+',required=True);q=ap.parse_args()
assert 1<=len(q.new_receipt_sha)<=3 and all(re.fullmatch(r'[0-9a-f]{64}',s) for s in q.new_receipt_sha)
old=pin(D/'H2-STRICT-LEDGER-16740.actual.json',L); t=json.loads(old.read_bytes())
assert t['range']==[4501,21236] and t['total']==16736 and t['verifiedUniqueCases']==16740 and t['registeredH2Total']==27004
assert [x['interval'] for x in t['disjointEvidence']]==[[23869,23869],[29204,29204],[30428,30428],[31310,31310]] 
m=pin(C/'CANDIDATE-MANIFEST.json','d9440a247957e36e6a450e7cdb7f5e4156bea08d94b443e561dc5212c5902ed1');pl=json.loads(m.read_bytes())['plans']
pin(D/'guard-567.py',G)
expected=(A,'1deff9b9ac2a1df266c248eb64fb95344ab8cad6c35c0ec7e805c6f6b41b06df','3d35dfb259798184215432459d6543737436c40b9800db1a84ee84a58f8b779e','8852cc976d6ae3d9d0e47be5980db57770b6f0f44f811a411687bd5723bb75ec')
previous=[]
for i,(e,sha) in enumerate(zip(t['evidence'][-4:],expected),1):
    assert e['part']==i and e['originalActualSHA256']==sha
    va=json.loads(pin(C/f'WiderH2V38Part{i:02d}.local.actual.json',sha).read_bytes())
    assert va['strictOriginalSubwindowVerified'] and va['exit']==0 and not va['diagnostics'] and va['guard'] is None and va['range']==e['interval']
    previous.append([i,sha,va['range']])
end=21236;new=[]
for i,h in enumerate(q.new_receipt_sha,5):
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
assert t['total']==sum(x['count'] for x in t['evidence']) and t['verifiedUniqueCases']==16740+sum(x['count'] for x in new)
assert all(q0['interval'][0]>end for q0 in t['disjointEvidence'])
if len(new)==3:assert t['verifiedUniqueCases']==17764 and t['range'][1]==22260
out=D/f'H2-STRICT-LEDGER-{t["verifiedUniqueCases"]}.actual.json';out.open('x').write(json.dumps(t,sort_keys=True,indent=2)+'\n');print(out.name,H(out),t['range'],t['verifiedUniqueCases'])
