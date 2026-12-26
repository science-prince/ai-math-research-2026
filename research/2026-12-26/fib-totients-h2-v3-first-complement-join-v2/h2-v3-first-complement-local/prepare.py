"""Construct the immutable local V3 first-complement bridge, without compiling."""
from pathlib import Path
from hashlib import sha256
import json,re
Q=Path(__file__).resolve().parent
P=Q.parent
def sha(p):return sha256(p.read_bytes()).hexdigest()
def pin(p,h):
    assert p.is_file() and not p.is_symlink() and sha(p)==h,p
    return p
lo,hi=13365,19412
path=P/'h2-verified-prefix-ledger-15008-with-18151-and-30428-and-31310.actual.json'
ledger=pin(path,'fb855a6bba9d10acab456830266d37632995f4909372fafab13cdec36a06c95b')
segments=[a for a in json.loads(ledger.read_bytes())['evidence'] if a['interval'][0]<=hi and lo<=a['interval'][1]]
assert segments and len(segments)==14
S=P/'h2-7840-plus-complement-official-v1/candidate-v3-four-way/reductions'
c,=S.glob('*.lean')
assert c.stat().st_size==4884
raw=pin(c,'0fd18cc25ce62a58d4acc739cd51f83e479257eb0c5cdf41ffeb3990d97dde74').read_text()
st=raw.index('def H2 : Prop :=\n');en=raw.index('\n\n/-- Second complementary interval',st)
H2=raw[st:en]
assert '13364 < n → n ≤ 19412' in H2 and H2.count('sizeCompatible99989')==3 and H2.count('sizeCompatible2000001')==3
lock=[];n=lo
for a in segments:
    x,y=a['interval'];pr=a['publicAuditName']
    assert x==n and a['count']==y-x+1
    n=y+1
    p=pin(P/a['source'],a['sourceSHA256'])
    assert p.stem+'.covered'==pr and f'theorem covered : Claim {x} {y}' in p.read_text()
    on,ob,oh=a['compiledArtifact']
    o=pin(p.with_name(on),oh)
    assert o.stat().st_size==ob and p.stem==o.stem
    lock.append(dict(interval=a['interval'],proof=pr,source=a['source'],sourceSHA256=sha(p),
                     artifact=[str(o.relative_to(P)),ob,sha(o)],actualReceiptSHA256=a['originalActualSHA256']))
assert n>hi and len({a['proof'] for a in lock})==14
paths=sorted({str((P/a['source']).parent.relative_to(P)) for a in lock})
out=['import '+a['proof'].split('.')[0] for a in lock]+['','namespace WiderV3FirstComplementV1','',
    '-- Verbatim first complement of the exact V3 UNVERIFIED reduction candidate.',
    '-- This bridge proves the comparison without using any of the inherited premises.',
    H2,'','theorem unconditional : ∀ n : ℕ, 13364 < n → n ≤ 19412 →',
    '    (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient := by',
    '  intro n hn hu']
space='  '
for j,a in enumerate(lock[:-1]):
    x,y=a['interval'];pr=a['proof']
    out+= [space+f'by_cases h{j} : n ≤ {y}',space+f'· exact {pr} n (by omega) h{j}',
           space+'·']
    space+='  '
out += [space+f'exact {lock[-1]["proof"]} n (by omega) (by omega)','',
        'theorem firstComplement : H2 := by','  unfold H2',
        '  intro n hn hu _ _ _ _','  exact unconditional n hn hu','',
        '#print axioms unconditional','#print axioms firstComplement','',
        'end WiderV3FirstComplementV1','']
s='\n'.join(out)
assert s.count('sizeCompatible99989')==3 and not re.search(r'\b(sorry|admit|native_decide)\b',s)
p=Q/'WiderV3FirstComplementV1.lean';p.open('x').write(s)
info=dict(range=[lo,hi],count=hi-lo+1,compiledLocally=False,officialStockVerified=False,
          noNewCaseCredit=True,verifiedParentLedgerSHA256=sha(ledger),candidateSHA256=sha(c),
          verbatimV3H2DefinitionSHA256=sha256(H2.encode()).hexdigest(),exactTouchedAntecedents=4,
          imports=lock,directImportDirectories=paths,
          source=[p.name,p.stat().st_size,sha(p)])
(Q/'STATIC-MANIFEST.json').open('x').write(json.dumps(info,sort_keys=True,indent=2)+'\n')
print(json.dumps(dict(range=info['range'],cases=info['count'],imports=len(lock),source=info['source'])))
