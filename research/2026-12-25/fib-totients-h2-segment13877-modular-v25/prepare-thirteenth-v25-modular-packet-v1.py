"""Replace one certified original residual marker by its exact typed theorem. No Lean run."""
from pathlib import Path
from hashlib import sha256
import re,json
P=Path(__file__).resolve().parent;D=P/'h2-cached-segments-v79'
def sha(b):return sha256(b).hexdigest()
def get(file,h):
    p=P/file;x=p.read_bytes();assert sha(x)==h and not p.is_symlink(),file;return x
S='068bcf31cf14faecf8f431ac2609ff027527ea834a731c75c1b70f1b05f2f317'
L='a463ce57e74d7001eb0d46b0e876ffa799cfcc8657218027933ef2db40b375e8'
W='a3f39a97833e73e551f7719774db8c6854a02765f7ed6edd3c54e9d25fee1ebe'
F='bce990ff667548b873ad0dd1748e7a953db5aff4faa9846adc4c1b805f7c7cc1'
source=get('h2-cached-segments-v79/WiderH2Segment13877.lean',S)
plan=json.loads(get('hard-n14209-v24.static.json',W))
ledger=json.loads(get('h2-verified-prefix-ledger-9376.actual.json',L))
actual=json.loads(get('h2-cached-segments-v79/hard-n14209-row-v24.local.actual.json',F))
assert (ledger['range'],ledger['total'],ledger['verifiedUniqueCases'])==([4501,13876],9376,9377)
assert actual['strictTrustedFullOriginalRow'] and actual['caseWindow']==[14209,14209]
assert actual['exit']==0 and not actual['diagnostics'] and actual['guard'] is None
assert actual['verifiedUniqueCasesAfter']==9378 and actual['noncontiguousNewCases']==1
assert actual['referencePrefixLedgerSHA']==L and actual['source']==plan['source']
pV=actual['source'];proof=get('h2-cached-segments-v79/'+pV[0],pV[2]).decode()
a=actual['resultingArtifacts'][0]
assert a==['WiderHard14209V24.olean',418680,'115305b738d3f3e81f8ef8584e82f80850fc34c3afe80608c566137e8933150e']
assert len(get('h2-cached-segments-v79/'+a[0],a[2]))==a[1]
assert 'theorem actualComparison : (Nat.fib 14209).totient ≠ (Nat.fib 14210).totient :=' in proof
ns='WiderH2Segment13877ModularV25'
s=source.decode()
words=re.findall(r'^private def word[0-9]+ : Nat := [0-9]+$',s,re.M)
assert len(words)==16
u=s.index('private def rows1 : List Row := [');v=s.index('private def rows2 : List Row := [')
one=s[u:v]
assert re.findall(r'⟨\d+,',one)==['⟨14209,'] and 'private def packet1 : Packet :=' in one
r=re.search(r'⟨14209,104905,true,.*?⟩',one).group()
assert re.search(r'⟨14209,104905,true,.*?⟩',proof).group()==r and sha(r.encode())==plan['exactOldRowLiteralSHA']
patch="""private def packet1 : Packet :=
  ⟨[14209], by
    intro i hi
    have h : i=14209 := List.mem_singleton.mp hi
    subst i
    exact WiderHardWheel14209V24.actualComparison⟩

"""
z=s[:u]+patch+s[v:]
z=z.replace('import WiderH2AdaptiveDevCore','import WiderHard14209V24').replace('WiderH2Segment13877',ns)
assert re.findall(r'^private def word[0-9]+ : Nat := [0-9]+$',z,re.M)==words
assert 'theorem covered : Claim 13877 14388' in z
out=z.encode();f=D/(ns+'.lean');f.open('xb').write(out)
b=dict(scope='Static single original-predicate replacement for the next 512-case local window. No new cases or theorem until separate strict verification.',
 originalCatalogSource=['WiderH2Segment13877.lean',len(source),S],newSource=[f.name,len(out),sha(out)],
 exactRowComparisonIndex=14209,exactRowSourceSHA=sha(r.encode()),range=[13877,14388],initialContiguous=9376,
 remainingOriginalResidualRowCount=3,expectedFinalAudit=ns+'.covered',priorLedgerSHA=L,wholeTableUnchangedPackedWordCount=16,
 importedV24Source=pV,importedV24ActualSHA=F,importedV24Artifact=a,staticV24PlanSHA=W,extraCasesClaimed=0)
print(json.dumps(b,sort_keys=True,indent=2))
