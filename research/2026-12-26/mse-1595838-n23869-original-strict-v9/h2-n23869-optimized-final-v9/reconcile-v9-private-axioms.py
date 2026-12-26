"""Reconcile only the exact V9 raw kernel run; no subprocess or compiler use."""
from pathlib import Path
from hashlib import sha256
import re,json
D=Path(__file__).resolve().parent; B=D.parent; N='WiderRaw23869ComparisonV9'
H=lambda p:sha256(p.read_bytes()).hexdigest()
def pin(p,h,n=None):
    assert p.is_file() and not p.is_symlink() and H(p)==h and (n is None or p.stat().st_size==n),p
    return p
orig=pin(D/(N+'.local.actual.json'),'4b4d5e6b68cc9edb2e64ca3a98dac0eab3c8ec7e834f932076f928e075c1efe2')
j=json.loads(orig.read_bytes())
assert j['module']==N and j['exit']==0 and j['guard'] is None and not j['diagnostics']
assert not j['strictVerified'] and j['newComparisonCases']==0 and not j['officialStockVerified']
assert j['toolchain']=='Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
assert 0<j['peakRSSKiB']<4456448 and j['minAvailableKiB']>=1572864 and j['startAvailableKiB']>=6291456 and 0<j['wallSec']<150
source=pin(D/(N+'.lean'),'95a52504507b6a7050eca697d6f09f68416d9c829b4f04c52e0fdd5164e8b4a8',10058)
s=source.read_text()
assert j['source']==[source.name,source.stat().st_size,H(source)]
assert s.count('theorem comparison : (Nat.fib 23869).totient ≠ (Nat.fib 23870).totient := by')==1
assert len(re.findall(r'^namespace '+N+r'$',s,re.M))==1 and len(re.findall(r'^end '+N+r'$',s,re.M))==1
assert not re.search(r'^(?!\s*/)[^\n]*\b(sorry|admit|native_decide)\b',s,re.M)
pp=pin(D/'PINNED-FINAL-V9.json','b0d94d209edeb5f4b24494872dd347e7256ef6259221bc788b8d475df1c7e210')
assert j['pinsSHA']==H(pp)
pm=json.loads(pp.read_bytes()); assert list(pm)==[N] and pm[N]['bytes']==source.stat().st_size and pm[N]['sha256']==H(source)
guard=pin(D/'guard-final-v9.py','68cb079dde2242da22131a602420a6a1089f9dce1dfb775077e4a0d1c2e818ec')
g=guard.read_text(); assert "'--trust=0','--threads=1','-DwarningAsError=true'" in g and 'set(ax)==wanted' in g
log=pin(D/(N+'.local.log'),'725a68b650786dde13af39b71b839fcbeff2c315ad6def2ceedca588b38c66fa',506)
assert j['rawSHA256']==H(log) and j['rawBytes']==log.stat().st_size
artifact=pin(D/(N+'.olean'),'b7b22e855bddcedf1adbbfc8550b38a9455d53b08e41ad2ee8127e04123ff7ec',323384)
assert j['resultingArtifacts']==[[artifact.name,artifact.stat().st_size,H(artifact)]]
anchors={'WiderGlobalUnsignedRankGateV1','WiderStrippedRawAPGateV3','WiderUnsignedEulerLossV3','WiderRankWheelProductV1'}
raw_nodes={'WiderRaw23869'+v+'V4' for v in ('Shared','JoinAllAP','Identities','KnownSupport','PrimesSmall','PrimesLarge',*(f'Chunks{k:02d}' for k in range(1,5)))}
assert set(pm[N]['imports'])<set(j['verifiedPrerequisites'])==anchors|raw_nodes
for nm,h in j['verifiedPrerequisites'].items():
    if nm in ('WiderGlobalUnsignedRankGateV1','WiderStrippedRawAPGateV3','WiderUnsignedEulerLossV3'):
        td={'WiderGlobalUnsignedRankGateV1':'global-unsigned-v1','WiderStrippedRawAPGateV3':'stripped-raw-ap-v3','WiderUnsignedEulerLossV3':'linear-tail-v3'}[nm]
        rp=pin(B/('h2-n23869-'+td)/(nm+'.local.actual.json'),h)
    elif nm=='WiderRankWheelProductV1':
        rp=pin(B/'h2-rank-wheel-min-product-lean-v1/generic-v1.local.actual.json',h)
    else:
        assert nm.startswith('WiderRaw23869') and nm.endswith('V4')
        rp=pin(B/'h2-n23869-optimized-raw-v4'/(nm+'.local.actual.json'),h)
    q=json.loads(rp.read_bytes()); assert q['exit']==0 and q['guard'] is None and not q['diagnostics']
    for nm2,b2,h2 in q['resultingArtifacts']:pin(rp.parent/nm2,h2,b2)
private=('noSmall','fiberEuler','checkedGap');pub='comparison'
assert re.findall(r'^#print axioms (\w+)$',s,re.M)==[*private,pub]
assert all(re.search(r'^private theorem '+z+r'\b',s,re.M) for z in private)
assert re.search(r'^theorem '+pub+r'\b',s,re.M)
exact_names={N+'.'+p:('_private.'+N+'.0.'+N+'.' if p in private else N+'.')+p for p in (*private,pub)}
raw=log.read_text(); pat=re.compile(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$",re.M)
match=pat.findall(raw)
assert not pat.sub('',raw).strip() and len(match)==len(exact_names) and len({k for k,v in match})==len(match)
audit={k:[w.strip() for w in v.split(',')] for k,v in match}
assert audit==j['parsedAudits'] and set(audit)==set(exact_names.values())
assert set(audit)!=set(exact_names) and set(audit)-set(exact_names)=={exact_names[N+'.'+p] for p in private}
assert all(w==['propext','Classical.choice','Quot.sound'] for w in audit.values())
normal={n:audit[k] for n,k in exact_names.items()}
old=pin(B/'h2-verified-prefix-ledger-15072-with-18151-and-30428-and-31310.actual.json','889423d98b23c1d09274189cc472ebf04014045b80ee6dbf7008174efabe757c')
v=json.loads(old.read_bytes())
assert v['range']==[4501,19572] and v['total']==15072 and v['verifiedUniqueCases']==15075 and v['registeredH2Total']==27004
assert len(v['disjointEvidence'])==3 and sorted(o['interval'] for o in v['disjointEvidence'])==[[29204,29204],[30428,30428],[31310,31310]]
assert 23869>v['range'][1] and all(o['interval']!=[23869,23869] for o in v['disjointEvidence'])
independent=pin(B/'h2-n23869-optimized-raw-v4/OPTIMIZED-RAW-V4.actual.json','9d258be75c60df445863c1a663788325a558a97eb6dd482fcb8226031dbbe33e')
new=dict(scope='Offline independent exact private-name reconciliation of strict local Lean output. Original run unmodified.',module=N,
    exactFixedComparison='(Nat.fib 23869).totient ≠ (Nat.fib 23870).totient',
    normalizationReason='Original wrapper missed three exact private theorem name prefixes; all four raw audits match their actual declarations.',
    auditsRaw=audit, exactNameMapping=exact_names, normalizedAudits=normal, strictLocalVerified=True, newComparisonCases=1,
    conservativeOriginalReceiptSHA256=H(orig), source=j['source'], pinsSHA256=H(pp), guardScriptSHA256=H(guard),
    rawSHA256=H(log), rawBytes=j['rawBytes'], compiledArtifact=j['resultingArtifacts'][0], upstreamStockVerified=False,
    exit=j['exit'], guard=j['guard'], toolchain=j['toolchain'], wallSec=j['wallSec'], peakRSSKiB=j['peakRSSKiB'],
    startAvailableKiB=j['startAvailableKiB'], minAvailableKiB=j['minAvailableKiB'], appliedCompilerOptions=['--trust=0','--threads=1','-DwarningAsError=true'],
    diagnostics=j['diagnostics'], verifiedPrerequisites=j['verifiedPrerequisites'])
enc=lambda q:(json.dumps(q,sort_keys=True,indent=2,ensure_ascii=False)+'\n').encode()
nb=enc(new); newSH=sha256(nb).hexdigest()
v['scope']='contiguous plus verified disjoint strict local exact comparisons; no official H2 verdict'
v['priorLedgerSHA256']=H(old);v['verifiedUniqueCases']+=1
v['disjointEvidence'].append(dict(actualSHA256=H(orig),receiptSupplementSHA256=newSH, compiledArtifact=j['resultingArtifacts'][0], count=1,
    interval=[23869,23869],publicAuditName=N+'.comparison', source=str(source.relative_to(B)),sourceSHA256=H(source),
    independentArithmeticAuditSHA256=H(independent),verificationKind='strict local unsigned rank AP quotient and rounded Euler loss'))
v['disjointEvidence'].sort(key=lambda o:o['interval'])
assert v['verifiedUniqueCases']==v['total']+len(v['disjointEvidence'])==15076
lp=D/'H2-STRICT-LEDGER-15076.actual.json';cp=D/(N+'.local.strict.reconciled.json')
assert all(not p.exists() and not p.is_symlink() for p in (cp,lp))
cp.open('xb').write(nb);lp.open('xb').write(enc(v))
print('Strict local exact n=23869:',newSH,'verified ledger',H(lp),v['verifiedUniqueCases'],'/',v['registeredH2Total'])
