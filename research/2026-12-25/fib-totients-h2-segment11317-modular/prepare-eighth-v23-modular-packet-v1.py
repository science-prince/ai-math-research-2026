"""Replace exactly one unchanged residual row by its pinned theorem; staged Lean only."""
from pathlib import Path
from hashlib import sha256
import re,json
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79'
def sha(b):return sha256(b).hexdigest()
def get(file,h):
    p=P/file;x=p.read_bytes();assert sha(x)==h and not p.is_symlink(),file;return x
S='2dbe18cde1b1f4ab272228cc91c8529e452a417890a7298bf0600c5a4339d0cb'
L='db4dd49ac3b7c5ea31ea51f1bbcb8ac58d0571bfbc5a6a6a73757710d470707e'
W='a0fae482a2a98332029bd7313effcd10d15d69b0ebf4f4104a5c6612a269ce40'
source=get('h2-cached-segments-v79/WiderH2Segment11317.lean',S)
plan=json.loads(get('hard-n11570-v21-v22.static.json',W))
ledger=json.loads(get('h2-verified-prefix-ledger-6816.actual.json',L))
assert (ledger['range'],ledger['total'],ledger['verifiedUniqueCases'])==([4501,11316],6816,6817)
v21=plan['dataSource']['source'];v22=plan['perWheelAndFinalSource']['source']
data=get('h2-cached-segments-v79/'+v21[0],v21[2]).decode()
proof=get('h2-cached-segments-v79/'+v22[0],v22[2]).decode()
assert 'theorem actualComparison : (Nat.fib 11570).totient ≠ (Nat.fib 11571).totient :=' in proof
ns='WiderH2Segment11317ModularV23'
s=source.decode()
words=re.findall(r'^private def word[0-9]+ : Nat := [0-9]+$',s,re.M)
assert len(words)==16
u=s.index('private def rows4 : List Row := [');v=s.index('private def rows5 : List Row := [')
one=s[u:v]
assert re.findall(r'⟨\d+,',one)==['⟨11570,'] and 'private def packet4 : Packet :=' in one
r=re.search(r'⟨11570,751805,true,.*?⟩',one).group()
assert re.search(r'⟨11570,751805,true,.*?⟩',data).group()==r
patch="""private def packet4 : Packet :=
  ⟨[11570], by
    intro i hi
    have h : i=11570 := List.mem_singleton.mp hi
    subst i
    exact WiderHardWheel11570V22.actualComparison⟩

"""
z=s[:u]+patch+s[v:]
z=z.replace('import WiderH2AdaptiveDevCore','import WiderHardWheel11570V22').replace('WiderH2Segment11317',ns)
assert re.findall(r'^private def word[0-9]+ : Nat := [0-9]+$',z,re.M)==words
assert 'theorem covered : Claim 11317 11828' in z
out=z.encode();f=D/(ns+'.lean');f.open('xb').write(out)
b=dict(scope='Static patch for eighth 512-case local window; imported proof and whole new interval must each be separately strictly verified.',
 originalCatalogSource=['WiderH2Segment11317.lean',len(source),S],newSource=[f.name,len(out),sha(out)],
 exactRowComparisonIndex=11570,exactRowSourceSHA=sha(r.encode()),range=[11317,11828],initialContiguous=6816,
 remainingOriginalResidualRowCount=11,expectedFinalAudit=ns+'.covered',priorLedgerSHA=L,wholeTableUnchangedPackedWordCount=16,
 importedV21Source=v21,importedV22Source=v22,staticV21V22PlanSHA=W,extraCasesClaimed=0)
print(json.dumps(b,sort_keys=True,indent=2))
