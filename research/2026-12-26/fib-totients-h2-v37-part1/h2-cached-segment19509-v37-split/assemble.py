"""Update exact contiguous and unique totals only through explicitly supplied clean receipts."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
D=Path(__file__).resolve().parent
P=D.parent
L='fb855a6bba9d10acab456830266d37632995f4909372fafab13cdec36a06c95b'
M='b31daa29ea74016d0745beb76c411c1c813b3458b87c051f42652f6a65a33817'
V36='dd00bee79d3a1817251ca631b8b05a2cb0b2b442d7b2d583c8a46098364266a3'
def sha(b):return sha256(b).hexdigest()
def exact(p,h):
    b=p.read_bytes()
    assert not p.is_symlink() and sha(b)==h,p
    return b
a=ArgumentParser()
a.add_argument('--receipt-sha',nargs='+',required=True)
args=a.parse_args()
assert 1<=len(args.receipt_sha)<=4
start=json.loads(exact(P/'h2-verified-prefix-ledger-15008-with-18151-and-30428-and-31310.actual.json',L))
plan=json.loads(exact(D/'STATIC-MANIFEST.json',M))
assert start['range']==[4501,19508] and start['total']==15008 and start['verifiedUniqueCases']==15011
assert sorted(r['interval'][0] for r in start['disjointEvidence'])==[29204,30428,31310]
end=19508
history=[]
for i,h in enumerate(args.receipt_sha,1):
    r=json.loads(exact(D/f'part{i}.local.actual.json',h))
    w=plan['parts'][i-1]
    assert r['strictOriginalSubwindowVerified'] and r['exit']==0 and r['guard'] is None and not r['diagnostics'] and not r['officialStockVerified']
    assert r['part']==i and r['pinnedV36ActualSHA']==V36 and r['previousSubwindowEvidence']==history
    assert r['splitManifestSHA']==M and r['priorCoverageLedgerSHA']==L and r['source']==w['source'] and r['range']==w['range']
    assert r['parsedAudits'].keys()=={w['proof']} and set(next(iter(r['parsedAudits'].values())))<={'propext','Classical.choice','Quot.sound'}
    lo,hi=r['range']
    assert lo==end+1 and r['newUnique']==hi-lo+1 and r['uniqueAfter']==15011+hi-19508
    _,n,b=r['source'];name,ss,hs=r['resultingArtifacts'][0]
    assert len(exact(D/r['source'][0],b))==n and len(exact(D/name,hs))==ss
    assert len(exact(D/f'part{i}.local.log',r['rawSHA256']))==r['rawBytes']
    e={'interval':r['range'],'count':r['newUnique'],'source':str(D.name+'/'+r['source'][0]),
       'sourceSHA256':r['source'][2],'verificationKind':'strict local exact V37 subwindow of unchanged rows and words',
       'originalActualSHA256':h,'logSHA256':r['rawSHA256'],'compiledArtifact':r['resultingArtifacts'][0],
       'publicAuditName':w['proof'],'actualSeconds':r['actualElapsedSec'],'splitManifestSHA':M,'part':i}
    start['evidence'].append(e)
    end=hi
    history.append([i,h,r['range']])
start['priorLedgerSHA256']=L
start['range'][1]=end
start['total']=end-4500
start['verifiedUniqueCases']=start['total']+3
assert start['total']==sum(e['count'] for e in start['evidence'])
assert all(not start['range'][0]<=r['interval'][0]<=end for r in start['disjointEvidence'])
b=(json.dumps(start,indent=2,sort_keys=True)+'\n').encode()
p=P/f"h2-verified-prefix-ledger-{start['total']}-with-18151-and-30428-and-31310.actual.json"
p.open('xb').write(b)
print(p.name,len(b),sha(b))
