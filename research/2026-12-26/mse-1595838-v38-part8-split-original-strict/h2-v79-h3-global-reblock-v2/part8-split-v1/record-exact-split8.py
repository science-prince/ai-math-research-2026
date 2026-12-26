"""Update the exact unique ledger from actual accepted parts; join is zero count."""
from pathlib import Path
from hashlib import sha256
from argparse import ArgumentParser
import json,re
D=Path(__file__).resolve().parent;P=D.parent;B=P.parent
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h,b=None):
 assert p.is_file() and not p.is_symlink() and H(p)==h and (b is None or p.stat().st_size==b),p
 return p
ap=ArgumentParser();ap.add_argument('--receipt-sha',nargs='+',required=True);ap.add_argument('--join-receipt-sha');a=ap.parse_args()
assert 1<=len(a.receipt_sha)<=2 and all(re.fullmatch(r'[0-9a-f]{64}',v) for v in a.receipt_sha)
assert a.join_receipt_sha is None or (len(a.receipt_sha)==2 and re.fullmatch(r'[0-9a-f]{64}',a.join_receipt_sha))
L='b9e3909213b002b38f210f1d599b1adb6e5c5f763cff54be5451c9120425741c';G='88060cdbe0d1fff9f649fb1ade449d7759aaf23293929a442d43bdcde7f3d856'
base=pin(P/'H2-STRICT-LEDGER-17764.actual.json',L);v=json.loads(base.read_bytes());assert v['range']==[4501,22260] and v['total']==17760 and v['verifiedUniqueCases']==17764
assert [o['interval'] for o in v['disjointEvidence']]==[[23869,23869],[29204,29204],[30428,30428],[31310,31310]]
M=pin(D/'STATIC-MANIFEST.json','088e2b24a384e9e67a374bfbdbcae1d2ddfea11474dadbcf9c894877d3cb5888');m=json.loads(M.read_bytes());assert m['previousLedgerSHA']==L
pin(D/'guard-8-split.py',G)
hist=[]
def receipt(tag,sha,plan,scope):
 name=Path(plan['source'][0]).stem;p=pin(D/(name+'.local.actual.json'),sha);r=json.loads(p.read_bytes())
 assert r['partTag']==tag and r['range']==scope and r['source']==plan['source'] and r['priorLedgerSHA']==L and r['previousSplitEvidence']==hist
 assert r['candidateSplitSHA']==H(M) and r['strictModuleVerified'] and not r['officialStockVerified'] and r['exit']==0 and r['guard'] is None and not r['diagnostics']
 assert r['digestOfGuardScript']==G and r['startAvailableKiB']>=6291456 and 0<r['peakRSSKiB']<=4456448 and 0<r['wallSec']<180
 assert set(r['parsedAudits'])=={plan['expectedAudit']} and all(set(ans)<={'propext','Classical.choice','Quot.sound'} for ans in r['parsedAudits'].values())
 n,z,h=r['source'];src=pin(D/n,h,z);n,z,h=r['resultingArtifacts'][0];pin(D/n,h,z);log=pin(D/(name+'.local.log'),r['rawSHA256'],r['rawBytes'])
 hist.append([tag,H(p),scope])
 return r,dict(interval=scope,count=r['newComparisonCases'],source=str(src.relative_to(B)),sourceSHA256=H(src),originalActualSHA256=H(p),logSHA256=H(log),
        compiledArtifact=r['resultingArtifacts'][0],publicAuditName=plan['expectedAudit'],actualSeconds=r['wallSec'],verificationKind='strict local exact part8 split V79 comparisons',
        reblockSplitManifestSHA=H(M),partTag=tag)
end=22260
for tag,sha,plan in zip(('A','B'),a.receipt_sha,m['parts']):
 r,e=receipt(tag,sha,plan,plan['scope']);lo,hi=r['range'];assert end+1==lo and r['newComparisonCases']==hi-lo+1
 v['evidence'].append(e);end=hi
if a.join_receipt_sha:
 r,e=receipt('join',a.join_receipt_sha,m['join'],m['originalRange']);assert r['newComparisonCases']==0 and end==22772
 assert 'reblockJoinedEvidence' not in v
 v['reblockJoinedEvidence']=[e]
v['range'][1]=end;v['total']=end-4500;v['priorLedgerSHA256']=L;v['verifiedUniqueCases']=v['total']+4
assert v['total']==sum(e['count'] for e in v['evidence']) and all(q['interval'][0]>end for q in v['disjointEvidence'])
assert v['verifiedUniqueCases']==(18276 if len(a.receipt_sha)==2 else 18084)
out=D/f'H2-STRICT-LEDGER-{v["verifiedUniqueCases"]}.actual.json';out.open('x').write(json.dumps(v,sort_keys=True,indent=2)+'\n');print(out.name,H(out),v['range'],v['verifiedUniqueCases'],'join verified?',bool(a.join_receipt_sha))
