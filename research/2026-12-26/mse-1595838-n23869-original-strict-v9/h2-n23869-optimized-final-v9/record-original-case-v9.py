"""Count nothing unless the exact final adjacent-Fibonacci comparison passed."""
from pathlib import Path
from hashlib import sha256
import json
D=Path(__file__).resolve().parent; B=D.parent
H=lambda p:sha256(p.read_bytes()).hexdigest()
old=B/'h2-verified-prefix-ledger-15072-with-18151-and-30428-and-31310.actual.json'
assert not old.is_symlink() and H(old)=='889423d98b23c1d09274189cc472ebf04014045b80ee6dbf7008174efabe757c'
v=json.loads(old.read_bytes()); assert v['range']==[4501,19572] and v['total']==15072 and v['verifiedUniqueCases']==15075 and v['registeredH2Total']==27004
name='WiderRaw23869ComparisonV9'; source=D/(name+'.lean'); r=D/(name+'.local.actual.json')
s=source.read_bytes().decode(); assert H(source)=='95a52504507b6a7050eca697d6f09f68416d9c829b4f04c52e0fdd5164e8b4a8'
assert 'theorem comparison : (Nat.fib 23869).totient ≠ (Nat.fib 23870).totient := by' in s
assert r.is_file() and not r.is_symlink()
j=json.loads(r.read_bytes())
assert j['module']==name and j['strictVerified'] and j['exit']==0 and j['guard'] is None and not j['diagnostics'] and not j['officialStockVerified']
assert j['newComparisonCases']==1 and j['source'][2]==H(source) and j['pinsSHA']=='b0d94d209edeb5f4b24494872dd347e7256ef6259221bc788b8d475df1c7e210'
assert name+'.comparison' in j['parsedAudits'] and set(j['parsedAudits'][name+'.comparison'])<={'propext','Classical.choice','Quot.sound'}
assert H(D/(name+'.local.log'))==j['rawSHA256']
a,=j['resultingArtifacts']; assert a[0]==name+'.olean' and (D/a[0]).stat().st_size==a[1] and H(D/a[0])==a[2]
assert {o['interval'][0] for o in v['disjointEvidence']}=={29204,30428,31310}
assert 23869>v['range'][1] and all(o['interval']!=[23869,23869] for o in v['disjointEvidence'])
independent=B/'h2-n23869-optimized-raw-v4/OPTIMIZED-RAW-V4.actual.json'
assert H(independent)=='9d258be75c60df445863c1a663788325a558a97eb6dd482fcb8226031dbbe33e'
v['scope']='contiguous plus verified disjoint strict local exact comparisons; no official H2 verdict'
v['priorLedgerSHA256']=H(old); v['verifiedUniqueCases']+=1
v['disjointEvidence'].append(dict(actualSHA256=H(r),compiledArtifact=a,count=1,interval=[23869,23869],
    publicAuditName=name+'.comparison',source=str(source.relative_to(B)),sourceSHA256=H(source),
    independentArithmeticAuditSHA256=H(independent),verificationKind='strict local optimized unsigned AP quotient plus rounded Euler-tail comparison'))
v['disjointEvidence'].sort(key=lambda row:row['interval'])
assert v['verifiedUniqueCases']==v['total']+len(v['disjointEvidence'])==15076
p=D/'H2-STRICT-LEDGER-15076.actual.json';p.open('x').write(json.dumps(v,sort_keys=True,indent=2)+'\n')
print('EXACT_LEDGER',p.name,H(p),'verifiedUniqueCases',v['verifiedUniqueCases'],'fullH2',v['registeredH2Total'])
