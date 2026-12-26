"""Verify the exact read-only evidence emitted by the private Colab monitor."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
import base64,gzip,json,re
D=Path(__file__).resolve().parent;P=D.parent
A=ArgumentParser();A.add_argument('--gzip-sha',required=True);A.add_argument('--b64-file',required=True,type=Path)
args=A.parse_args()
def sha(b):return sha256(b).hexdigest()
assert re.fullmatch(r'[a-f0-9]{64}',args.gzip_sha)
cipher=base64.b64decode(''.join(args.b64_file.read_text().split()),validate=True)
assert sha(cipher)==args.gzip_sha
s=gzip.decompress(cipher)
assert len(s)<512*1024
data=json.loads(s); assert isinstance(data,dict)
files={}
warm=[
'cff861e2f499b548f3f4fbe65bbae5249c147cdda55c0b9caf686984409bd32f',
'e83a98195c4c68d0b68f9c30de0e94a5c32d63f43b69a34a564bd88e7b2c6889',
'40af3704f43abad3e8eda37bc683668cb6781a30fb1cc32194b868dee303c9c7',
'bebf0b5cab30a56cc5a615dcc65918e7bc1a22428c03e0c55b1f29c7c57969f6',
'912d5594869608142bdb7ff11ce51597723af70434647641856b007e43f50190',
'3f500f7a7192a17c5b78746e29feeee9f5a843ca8830e21cc87a4aecb67d78d8',
'b24ba3346080d643093e327793c93bd7dfc4697cf77913d1000b0840512b6fe4',
'25143dfd3162cc0318b8b6aa10e04f30e1ab5635cc88e9c8a4b9b8b87b6f6975',
'8b0b2ac2b03412615ef69ecd09752ddb87c90eb62b109fe840823311fcfe66b2',
'f2b805a32535ba6a43a8c2c5ea18352ca9fd8c2f1efcd685c3e144c56ebae985',
'bff0bd9fbe04604cb943abe1cb3ed2649e16039f5de8a5cba9a532489acd118e']
anc={f'ancestor-{i:02d}.actual.json':x for i,x in enumerate(warm,1)}
expected=set(anc) | {'static-lint.actual.json','stage.actual.json','merged-lint.actual.json',
                     'official-stock.raw.log','official-stock.actual.json',
                     'gated-launch-v1.actual.json','v3-ready-for-stock.actual.json'}
optional={'official-verdict.actual.json','manual-stock-launch-v1.actual.json'}
assert expected<=set(data)<=expected|optional
assert not any((D/n).exists() or (D/n).is_symlink() for n in data)
for n,(h,b) in data.items():
    raw=base64.b64decode(b,validate=True);assert sha(raw)==h
    if n in anc:assert h==anc[n],n
    files[n]=raw
def J(n):return json.loads(files[n])
def jsha(n):return sha(files[n])
pins=(P/'controlled-stock-plan-v3-sparse/PINS.json').read_bytes()
assert sha(pins)=='65bd72f7b0fad2ad923d277ec5b1ef50348d9e1dc262dc369055bd66d70804ac'
p=json.loads(pins)
tree='278d29fffabac51ead928932ff9dd0733fc69654e876db4d780dd12e1e2c3ff7'
for n,a in zip(anc,p['ancestors']):
    j=J(n)
    assert j['ancestorModule']==a['module'] and j['sourceSHA']==a['sha256']
    assert j['exit']==0 and j['guard'] is None and j['strictOk'] and j['exactWarmAncestorVerified']
    assert j['publicExactSelectedTreeSHA']==tree and j['officialCheckerGitSourceMode']
lint=J('static-lint.actual.json')
assert lint['strictOk'] and lint['candidateSHA']==p['candidate'][2]
assert lint['exactHypothesisNormalizedSHA']==p['expectedHypothesisNormalizedSHA'] and p['expectedHypothesisCount']==4
st=J('stage.actual.json')
assert st['strictOk'] and st['exactSourceClosure'] and st['mergedLintSHA']==jsha('merged-lint.actual.json')
assert J('merged-lint.actual.json')['strictOk']
gate=[json.loads(l) for l in files['gated-launch-v1.actual.json'].splitlines()]
assert [g['state'] for g in gate]==['waiting','stopped']
rd=J('v3-ready-for-stock.actual.json')
assert rd['verifiedWarmAncestors']==rd['totalAncestors']==11 and rd['publicExactSelectedTreeSHA']==tree
native=J('official-stock.actual.json')
assert native['candidateSHA']==p['candidate'][2] and native['officialMain']==p['officialMain']
assert native['formalConjecturesHead']==p['formalConjecturesHead'] and native['checkedAncestorCount']==11
assert native['lintBaseEnabled'] and native['officialCheckerGitSourceMode'] and native['publicExactSelectedTreeSHA']==tree
assert native['logSHA']==jsha('official-stock.raw.log') and native['logBytes']==len(files['official-stock.raw.log'])
V=None
if 'official-verdict.actual.json' in files:
    assert native['verdictSHA']==jsha('official-verdict.actual.json')
    V=J('official-verdict.actual.json')
    assert native['verdict']==V
else:
    assert native['verdictSHA'] is None and native['verdict'] is None
if 'manual-stock-launch-v1.actual.json' in files:
    mm=[json.loads(x) for x in files['manual-stock-launch-v1.actual.json'].splitlines()]
    assert [x['state'] for x in mm]==['manual_stock_started','manual_stock_finished']
    assert mm[0]['verifiedWarmAncestors']==11 and mm[1]['receiptSHA']==jsha('official-stock.actual.json')
    assert mm[1]['exit']==(0 if native['strictOk'] else 1) or (not native['strictOk'] and mm[1]['exit']!=0)
ok=(native['exit']==0 and native['guard'] is None and V is not None and V.get('verdict')=='accepted' and
    V.get('theorem')==p['candidateTheorem'] and V.get('target')==p['candidateTarget'] and
    V.get('reason')=='kernel accepted; axioms within propext, Classical.choice, Quot.sound' and
    any(x.strip()=='OMA guard: ok' for x in V.get('log','').splitlines()) and
    b'Selective library staging fell back' not in files['official-stock.raw.log'] and
    b'already-proved rules were skipped' not in files['official-stock.raw.log'])
assert bool(ok)==bool(native['strictOk'])==bool(native['stockVerified'])
for n,b in files.items():(D/n).open('xb').write(b)
summary=dict(exactBundleSHA=args.gzip_sha,exactBundleBytes=len(cipher),verifiedWarmAncestors=11,
             officialStockReductionAccepted=bool(ok),fullH2Proof=False,uniqueLocalCasesAdded=0,
             actualStockSHA=jsha('official-stock.actual.json'),rawNativeReason=V.get('reason') if V else None,
             guard=native['guard'],exit=native['exit'],wallSec=native['wallSec'],candidateSHA=p['candidate'][2],
             files=[[n,len(b),sha(b)] for n,b in sorted(files.items())])
(D/'TRANSFER-VERIFIED.json').open('x').write(json.dumps(summary,indent=2,sort_keys=True)+'\n')
print(json.dumps(summary,sort_keys=True))
