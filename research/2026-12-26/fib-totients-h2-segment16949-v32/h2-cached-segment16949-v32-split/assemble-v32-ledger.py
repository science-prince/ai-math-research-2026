"""Update exact contiguous and unique totals only through explicitly supplied clean receipts."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
D=Path(__file__).resolve().parent
P=D.parent
L='79bf6f88dbae537681a1bfbc1b5feb2c63491d3a069cd6989b890453cf0b6bb7'
M='d0157e3653f97d334ed69cfcf2b26d79e00f0c00d163575c2ead7ef7165b735f'
N18='f7003970b9f6cc0cb36af929efb6c38b0d321f6d13080431845c7b567b39034a'
def sha(b):return sha256(b).hexdigest()
def exact(p,h):
    b=p.read_bytes()
    assert not p.is_symlink() and sha(b)==h,p
    return b
a=ArgumentParser()
a.add_argument('--receipt-sha',nargs='+',required=True)
args=a.parse_args()
assert 1<=len(args.receipt_sha)<=3
start=json.loads(exact(P/'h2-verified-prefix-ledger-12448-with-18151.actual.json',L))
plan=json.loads(exact(D/'v32-split.static.json',M))
assert start['range']==[4501,16948] and start['total']==12448 and start['verifiedUniqueCases']==12450
assert sorted(r['interval'][0] for r in start['disjointEvidence'])==[18151,29204]
end=16948
history=[]
for i,h in enumerate(args.receipt_sha,1):
    r=json.loads(exact(D/f'part{i}.local.actual.json',h))
    w=plan['parts'][i-1]
    assert r['strictOriginalSubwindowVerified'] and r['exit']==0 and r['guard'] is None and not r['diagnostics'] and not r['officialStockVerified']
    assert r['part']==i and r['pinnedN18151ActualSHA']==N18 and r['previousSubwindowEvidence']==history
    assert r['splitManifestSHA']==M and r['priorCoverageLedgerSHA']==L and r['source']==w['source'] and r['range']==w['period']
    assert r['parsedAudits'].keys()=={w['expectedAudit']} and set(next(iter(r['parsedAudits'].values())))<={'propext','Classical.choice','Quot.sound'}
    lo,hi=r['range']
    assert lo==end+1 and r['newUnique']==hi-lo+1 and r['uniqueAfter']==12450+hi-16948
    _,n,b=r['source'];name,ss,hs=r['resultingArtifacts'][0]
    assert len(exact(D/r['source'][0],b))==n and len(exact(D/name,hs))==ss
    assert len(exact(D/f'part{i}.local.log',r['rawSHA256']))==r['rawBytes']
    e={'interval':r['range'],'count':r['newUnique'],'source':str(D.name+'/'+r['source'][0]),
       'sourceSHA256':r['source'][2],'verificationKind':'strict local exact V32 subwindow of unchanged rows and words',
       'originalActualSHA256':h,'logSHA256':r['rawSHA256'],'compiledArtifact':r['resultingArtifacts'][0],
       'publicAuditName':w['expectedAudit'],'actualSeconds':r['actualElapsedSec'],'splitManifestSHA':M,'part':i}
    start['evidence'].append(e)
    end=hi
    history.append([i,h,r['range']])
start['priorLedgerSHA256']=L
start['range'][1]=end
start['total']=end-4500
start['verifiedUniqueCases']=start['total']+2
assert start['total']==sum(e['count'] for e in start['evidence'])
assert all(not start['range'][0]<=r['interval'][0]<=end for r in start['disjointEvidence'])
b=(json.dumps(start,indent=2,sort_keys=True)+'\n').encode()
p=P/f"h2-verified-prefix-ledger-{start['total']}-with-18151.actual.json"
p.open('xb').write(b)
print(p.name,len(b),sha(b))
