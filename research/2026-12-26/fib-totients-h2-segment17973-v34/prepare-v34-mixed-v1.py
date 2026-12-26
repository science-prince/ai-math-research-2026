"""Replace only the known n=18151 packet member with the already-audited theorem."""
from hashlib import sha256
from pathlib import Path
import json,re
P=Path(__file__).resolve().parent
D=P/'h2-cached-segments-v79'
S=D/'WiderH2Segment17973.lean'
def sha(b):return sha256(b).hexdigest()
def pin(p,h):
    b=p.read_bytes()
    assert not p.is_symlink() and sha(b)==h,p
    return b
d=pin(S,'92f2554764da5074bfca51a87837795774fc6c52ff890808a78c3a5f1ab87a97')
a=pin(P/'audit-restored-v34-v79-inputs-v3.raw.json','6639953916ab741ce9f7cbf6d06f7e12fefb2e0c456f6857cede2a23144aeb4a')
j=json.loads(a)
assert j['range']==[17973,18484] and j['cases']==512 and j['words']==16 and j['residualCoprimeProbes']==5028
assert j['residualRows']==[17989,18151,18290,18326,18332,18409,18425]
d1=D/'WiderH2Segment17973V34Mixed.lean'
t=d.decode()
assert t.count('import WiderH2AdaptiveDevCore\n')==1 and t.count('WiderH2Segment17973')==2
t=t.replace('import WiderH2AdaptiveDevCore\n','import WiderH2AdaptiveDevCore\nimport WiderRankWheel18151V5\n').replace('WiderH2Segment17973',d1.stem)
r='  ⟨18151,414429,true,[3, 7],[13]⟩,\n'
assert t.count(r)==1
t=t.replace(r,'')
old='private def residualPacket : Packet := (unite packet0 (unite packet1 packet2))'
pkt="""private def known18151 : Packet :=
  ⟨[18151], by
    intro n h
    have hn : n = 18151 := List.mem_singleton.mp h
    subst n
    exact WiderRankWheel18151V5.comparison⟩

private def residualPacket : Packet := unite known18151 (unite packet0 (unite packet1 packet2))"""
assert t.count(old)==1
t=t.replace(old,pkt)
orig=d.decode()
rs=lambda s:re.findall(r'  ⟨(\d+),[^\r\n]+⟩',s)
assert rs(orig)==str(j['residualRows']).replace('[','').replace(']','').split(', ')
assert rs(t)==[n for n in rs(orig) if n!='18151']
assert re.findall(r'^private def word[^\r\n]+',orig,re.M)==re.findall(r'^private def word[^\r\n]+',t,re.M)
assert t.count('Claim 17973 18484')==1
dr=P/'h2-rank-wheel-min-product-lean-v1'
HR='f7003970b9f6cc0cb36af929efb6c38b0d321f6d13080431845c7b567b39034a'
h=json.loads(pin(dr/'n18151-v5.local.actual.json',HR))
assert h['strictNewOriginalComparisonVerified'] and h['exit']==0 and h['guard'] is None
hb=t.encode()
d1.open('xb').write(hb)
print(json.dumps(dict(scope='Static exact repack: original sixteen words, six unchanged residual rows and the already strictly verified n=18151 singleton.',
    range=j['range'],priorNumericalAuditSHA=sha(a),originalSource=[S.name,len(d),sha(d)],source=[d1.name,len(hb),sha(hb)],
    originalObservedProbes=j['residualCoprimeProbes'],unchangedRowProbes=4962,oldRowOrder=list(map(int,rs(orig))),unchangedRows=list(map(int,rs(t))),
    singleton=18151,knownActualSHA=HR,knownArtifact=h['resultingArtifacts'][0],knownGenericActualSHA=h['pinnedGenericActualSHA'],
    expectedAudit=d1.stem+'.covered',words=16,routePayloadSHA=j['routePayloadSHA256']),indent=2,sort_keys=True))
