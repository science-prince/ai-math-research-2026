"""Stage 512 original H2 comparisons, replacing one pre-verified residual by its exact theorem."""
from pathlib import Path
from hashlib import sha256
import json,re

P=Path(__file__).resolve().parent
D=P/'h2-cached-segments-v79'
S='ce11b0f49851d3bf9566ad086448fcd93e14e9a195ac7e02ecdf956ec9fcf1c5'
L='19fdaefcd280e80cf989925f337b28d3bf9a28b1212a3a139e78d4096bec68d2'
A='5d44e5b295187cf543537847b6926ed1682f807a349d7f44b109b0d696b6f49a'
V='a8b635be424e194e89b202354811239e936241900a4d899bc998fbb63dab29b3'
R='3e46fadebaebd9df3e1a2ba1cceb3740e3bc6492773c4ffa521d32efb49c6cfa'
def sha(buf):return sha256(buf).hexdigest()
def pinned(path,h):
    p=P/path
    assert not p.is_symlink(),path
    x=p.read_bytes()
    assert sha(x)==h,path
    return x
src = D/'WiderH2Segment14389.lean'
s=pinned(src.relative_to(P),S).decode()
ledger=json.loads(pinned('h2-verified-prefix-ledger-9888.actual.json',L))
v26=json.loads(pinned('h2-cached-segments-v79/hard-n14791-row-v26.local.actual.json',A))
static=json.loads(pinned('hard-n14791-v26.static.json',V))
assert ledger['range']==[4501,14388] and ledger['total']==9888 and ledger['verifiedUniqueCases']==9889
assert [e['interval'] for e in ledger['disjointEvidence']]==[[29204,29204]]
assert v26['exit']==0 and not v26['diagnostics'] and v26['guard'] is None and v26['strictTrustedFullOriginalRow']
assert v26['caseWindow']==[14791,14791] and v26['verifiedUniqueCasesAfter']==9890
assert v26['referencePrefixLedgerSHA']==L and v26['source']==static['source'] and v26['originalRowLiteralSHA']==R
name,sz,h=v26['source']
old_proof=pinned('h2-cached-segments-v79/'+name,h).decode()
assert 'theorem actualComparison : (Nat.fib 14791).totient ≠ (Nat.fib 14792).totient :=' in old_proof
artifact,b,hb=v26['resultingArtifacts'][0]
assert len(pinned('h2-cached-segments-v79/'+artifact,hb))==b
u=s.index('private def rows2 : List Row := [')
v=s.index('private def residualPacket : Packet :=')
old=s[u:v]
assert re.findall(r'⟨\d+,',old)==['⟨14791,'] and 'private def packet2 : Packet :=' in old
row=re.search(r'⟨14791,454213,true,.*?⟩',old).group()
assert row==re.search(r'⟨14791,454213,true,.*?⟩',old_proof).group() and sha(row.encode())==R
patch="""private def packet2 : Packet :=
  ⟨[14791], by
    intro i hi
    have h : i=14791 := List.mem_singleton.mp hi
    subst i
    exact WiderHardWheel14791V26.actualComparison⟩

"""
ns='WiderH2Segment14389ModularV27'
new=(s[:u]+patch+s[v:]).replace('import WiderH2AdaptiveDevCore','import WiderHard14791V26').replace('WiderH2Segment14389',ns)
words=lambda s: re.findall(r'^private def word[0-9]+ : Nat := [0-9]+$',s,re.M)
assert len(words(s))==16 and words(s)==words(new)
assert 'theorem covered : Claim 14389 14900' in new
f=D/(ns+'.lean')
buf=new.encode()
f.open('xb').write(buf)
out=dict(scope='Static single original proof replacement; 512-case candidate, zero new Lean cases until a separate kernel check.',
    originalCatalogSource=[src.name,len(s.encode()),S],newSource=[f.name,len(buf),sha(buf)],range=[14389,14900],
    exactRowComparisonIndex=14791,exactRowSourceSHA=R,remainingOriginalResidualRowCount=4,
    priorLedgerSHA=L,initialContiguous=9888,initialUnique=9890,wholeTableUnchangedPackedWordCount=16,
    expectedFinalAudit=ns+'.covered',importedV26Source=v26['source'],importedV26ActualSHA=A,
    importedV26Artifact=v26['resultingArtifacts'][0],staticV26PlanSHA=V,extraCasesClaimed=0)
print(json.dumps(out,sort_keys=True,indent=2))
