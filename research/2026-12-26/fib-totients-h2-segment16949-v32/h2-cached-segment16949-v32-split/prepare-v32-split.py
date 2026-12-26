"""Repackage the sixteen original words and six residual rows into three disjoint proof files."""
from hashlib import sha256
from math import gcd
from pathlib import Path
import json,re
D=Path(__file__).resolve().parent
P=D.parent
H='f30b279c21edd2d1331450638c008bd92d7510ccea53bf06330b88f408edacff'
L='79bf6f88dbae537681a1bfbc1b5feb2c63491d3a069cd6989b890453cf0b6bb7'
A='64dd9696d74e9bcc130a3c33004619e699ac444eea09be62eb8519695c5c4e7d'
def sha(b):return sha256(b).hexdigest()
def pin(p,h):
    b=p.read_bytes()
    assert not p.is_symlink() and sha(b)==h,p
    return b
raw=pin(P/'h2-cached-segments-v79/WiderH2Segment16949.lean',H)
assert len(raw)==17761
s=raw.decode()
ledger=json.loads(pin(P/'h2-verified-prefix-ledger-12448-with-18151.actual.json',L))
assert ledger['range']==[4501,16948] and ledger['verifiedUniqueCases']==12450
assert ledger['priorLedgerSHA256']==A and sorted(z['interval'][0] for z in ledger['disjointEvidence'])==[18151,29204]
ar=(D/'whole-range-independent.raw.json').read_bytes()
a=json.loads(ar)
assert a['priorLedgerSHA256']==A and a['sourceSHA256']==H and a['range']==[16949,17460]
assert a['arithmeticRecordsSHA256']=='2eca3782b222dfd0c607a1dbb17714856e5251fb40636f9a149d8b1d85bf64fa'
assert ('residualCoprimeProbes' in a and a['residualCoprimeProbes']==10513 and a['cases']==512 and a['words']==16)
T={z[0]:z for z in json.loads(pin(P/'h2-adaptive-minimum-cutoff-exact.table.json','e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'))}
def probes(n):
    _,B,m,_,_,ds=T[n]
    c=0
    for r in ds:
        stride=(4 if m%2 else (2 if r%2 else 1))*r
        for residue in (1,2*r-1 if m%2 else stride-1):
            lo=max(0,(1001-residue)//stride+1)
            hi=max(0,(B-residue)//stride+1)
            c+=sum(gcd(residue+stride*j,30030)==1 for j in range(lo,hi))
    return c
Rs=list(re.finditer(r'^private def rows(\d+) : List Row := \[',s,re.M))
Ws=list(re.finditer(r'^private def word(\d+) : Nat := (\d+)$',s,re.M))
rEnd=s.index('private def residualPacket : Packet :=')
wEnd=s.index('theorem covered : Claim 16949 17460 :=')
head=s[:Rs[0].start()]
rr={};ww={}
for i,r in enumerate(Rs):
    rid=int(r.group(1))
    frag=s[r.start():(Rs[i+1].start() if i+1<len(Rs) else rEnd)]
    n,=map(int,re.findall(r'⟨(\d+),\d+,(?:true|false),',frag))
    assert f'private def packet{rid} : Packet :=' in frag
    rr[n]=(rid,frag)
for i,r in enumerate(Ws):
    n,val=map(int,r.groups())
    frag=s[r.start():(Ws[i+1].start() if i+1<len(Ws) else wEnd)]
    assert f'private theorem interval{n} : Claim {n} {n+31} :=' in frag
    ww[n]=(val,frag)
assert list(rr)==a['residualRows'] and list(ww)==list(range(16949,17461,32))
assert sha(b''.join(v.to_bytes(32,'little') for v,_ in ww.values()))==a['routePayloadSHA256']
def compose(q,op):
    assert q
    if len(q)==1:return q[0]
    i=len(q)//2
    return '('+op+' '+compose(q[:i],op)+' '+compose(q[i:],op)+')'
parts=[];used=[];points=[]
for ix,(lo,hi) in enumerate(((16949,17172),(17173,17204),(17205,17460)),1):
    ir=[n for n in rr if lo<=n<=hi]
    iw=list(range(lo,hi+1,32))
    assert hi+1==lo+32*len(iw)
    p=compose([f'packet{rr[n][0]}' for n in ir],'unite')
    h=compose([f'interval{n}' for n in iw],'glue')
    rText=[rr[n][1] for n in ir]
    wText=[ww[n][1] for n in iw]
    ns=f'WiderH2Segment{lo}V32Part{ix}'
    text=head.replace('WiderH2Segment16949',ns)+''.join(rText)+f'private def residualPacket : Packet := {p}\n\n'+''.join(wText)+f'theorem covered : Claim {lo} {hi} := {h}\n\n#print axioms covered\nend {ns}\n'
    out=D/(ns+'.lean')
    buf=text.encode()
    out.open('xb').write(buf)
    used+=iw;points+=ir
    parts.append(dict(part=ix,period=[lo,hi],wordIndices=iw,rows=ir,probeCounts=[probes(n) for n in ir],
       wordPayloadSHA=sha(b''.join(ww[n][0].to_bytes(32,'little') for n in iw)),
       rowTextSHA=[sha(t.encode()) for t in rText],exactWordTextSHA=[sha(t.encode()) for t in wText],
       expectedAudit=ns+'.covered',source=[out.name,len(buf),sha(buf)]))
assert used==list(ww) and points==list(rr)
assert [sum(p['probeCounts']) for p in parts]==[1888,5138,3487] and sum(sum(p['probeCounts']) for p in parts)==10513
print(json.dumps(dict(scope='Static exact split of the frozen arithmetic rows and words; no Lean or stock result yet.',
    pinnedCoverageLedgerSHA=L,arithmeticLedgerSHA=A,originalSource=['WiderH2Segment16949.lean',len(raw),H],
    originalArithmeticSHA=sha(ar),comparisonCount=512,parts=parts),indent=2,sort_keys=True))
