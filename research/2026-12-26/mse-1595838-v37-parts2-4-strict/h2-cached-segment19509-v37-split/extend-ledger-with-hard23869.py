"""Append only actual V37 successes without dropping or re-counting disjoint n23869."""
from hashlib import sha256
from pathlib import Path
from argparse import ArgumentParser
import json
D=Path(__file__).resolve().parent; B=D.parent
P=B/'h2-n23869-optimized-final-v9'
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h,n=None):
    assert p.is_file() and not p.is_symlink() and H(p)==h and (n is None or p.stat().st_size==n),p
    return p
ap=ArgumentParser();ap.add_argument('--new-receipt-sha',nargs='+',required=True); a=ap.parse_args()
assert 1<=len(a.new_receipt_sha)<=3
prior=pin(P/'H2-STRICT-LEDGER-15076.actual.json','3c35f8bfd2c15885baf660b02f1ce62232b9c38053ad7b27a32f765e15dadb3b');v=json.loads(prior.read_bytes())
notch=pin(P/'WiderRaw23869ComparisonV9.local.strict.reconciled.json','701ceb51b880dcaf6d91cff719e27170850f991c652912f5e2d0f7cc4649d5cb');special=json.loads(notch.read_bytes())
assert special['strictLocalVerified'] and special['newComparisonCases']==1 and special['exit']==0 and not special['diagnostics'] and special['guard'] is None and not special['upstreamStockVerified']
assert v['range']==[4501,19572] and v['total']==15072 and v['verifiedUniqueCases']==15076 and v['registeredH2Total']==27004
assert [x['interval'] for x in v['disjointEvidence']]==[[23869,23869],[29204,29204],[30428,30428],[31310,31310]]
def span(x):
    lo,hi=x['interval']; assert lo<=hi
    n=hi-lo+1
    assert x.get('count',n)==n
    return n
assert sum(map(span,v['disjointEvidence']))==4
assert v['disjointEvidence'][0]['receiptSupplementSHA256']==H(notch)
assert v['disjointEvidence'][0]['actualSHA256']==special['conservativeOriginalReceiptSHA256']
plan=pin(D/'STATIC-MANIFEST.json','b31daa29ea74016d0745beb76c411c1c813b3458b87c051f42652f6a65a33817');w=json.loads(plan.read_bytes())
priorv36='fb855a6bba9d10acab456830266d37632995f4909372fafab13cdec36a06c95b'
assert w['priorLedgerSHA256']==priorv36 and w['exactRowCount']==512
r1=pin(D/'part1.local.actual.json','994ec4be5b6a54a0d21d8c02b15cd386421de53aabc0596536df7172e8436467');j1=json.loads(r1.read_bytes())
assert j1['range']==[19509,19572] and j1['strictOriginalSubwindowVerified'] and j1['exit']==0 and j1['newUnique']==64
assert v['evidence'][-1]['originalActualSHA256']==H(r1)
end=19572; history=[[1,H(r1),j1['range']]]; new=[]; allowed={'propext','Classical.choice','Quot.sound'}
for i,sha in enumerate(a.new_receipt_sha,2):
    p=pin(D/f'part{i}.local.actual.json',sha); t=json.loads(p.read_bytes()); plan_i=w['parts'][i-1]
    assert t['part']==i and t['strictOriginalSubwindowVerified'] and t['exit']==0 and t['guard'] is None and not t['diagnostics'] and not t['officialStockVerified']
    assert t['splitManifestSHA']==H(plan) and t['priorCoverageLedgerSHA']==priorv36 and t['source']==plan_i['source'] and t['range']==plan_i['range']
    assert t['previousSubwindowEvidence']==history and t['parsedAudits'].keys()=={plan_i['proof']} and set(next(iter(t['parsedAudits'].values())))<=allowed
    assert t['requiredStartKiB']==6291456 and t['startAvailableKiB']>=6291456 and t['capKiB']==4456448 and t['actualPeakRSSKiB']<=4456448
    lo,hi=t['range'];assert lo==end+1 and t['newUnique']==hi-lo+1 and t['uniqueAfter']==15011+hi-19508
    name,sb,sh=t['source'];pin(D/name,sh,sb)
    bb,=t['resultingArtifacts'];pin(D/bb[0],bb[2],bb[1])
    raw=pin(D/f'part{i}.local.log',t['rawSHA256'],t['rawBytes'])
    new.append(dict(interval=t['range'],count=t['newUnique'],source=str((D/name).relative_to(B)),sourceSHA256=sh,originalActualSHA256=sha,
        logSHA256=H(raw),compiledArtifact=bb,publicAuditName=plan_i['proof'],actualSeconds=t['actualElapsedSec'],splitManifestSHA=H(plan),part=i,
        verificationKind='strict local exact V37 subwindow using unchanged route data'))
    end=hi;history.append([i,H(p),t['range']])
v['evidence'].extend(new);v['priorLedgerSHA256']=H(prior);v['range'][1]=end;v['total']=end-4500
assert v['total']==sum(r['count'] for r in v['evidence']) and all(o['interval'][0]>end for o in v['disjointEvidence'])
v['verifiedUniqueCases']=v['total']+sum(map(span,v['disjointEvidence']));assert v['verifiedUniqueCases']==15076+sum(o['count'] for o in new)
v['scope']='strict local original contiguous coverage plus verified disjoint singletons; no complete official H2 verdict'
b=(json.dumps(v,sort_keys=True,indent=2)+'\n').encode();out=D/f'H2-STRICT-LEDGER-{v["verifiedUniqueCases"]}.actual.json';out.open('xb').write(b)
print(out.name,H(out),v['range'],v['verifiedUniqueCases'],len(new),'new exact guarded subwindows')
