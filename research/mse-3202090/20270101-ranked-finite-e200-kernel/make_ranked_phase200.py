from pathlib import Path
from collections import Counter
import gzip,hashlib,json,re
src=Path('normalized-finite-witnesses.v2.json.gz').read_bytes()
assert hashlib.sha256(src).hexdigest()=='e730c011cac2651df826255f640edac436a61387b793ab5d8164b6d082be7102'
P=json.loads(gzip.decompress(src))
def tokens(r):
    x=int(r['encoded11'],16)
    ws=[(x>>(11*i))%2048 for i in range(r['words11'])]
    t=[]
    i=0
    while i<len(ws):
        w=ws[i]; i+=1
        if w in (0,1): t.append(w)
        elif w==2:
            t.append(65536+P['divisors'][ws[i]]);i+=1
        else:
            q=w-3; t.append(2+3*P['moduli'][q//3]+q%3)
    return t
F=Counter()
for ps in P['phase'].values():
    for r in ps: F.update(tokens(r))
rank=sorted(F,key=lambda z:(-F[z],z))
i_of={z:i for i,z in enumerate(rank)}
assert len(rank)==2066
def enc(z):
    if z<224: return [z]
    return [224+((z-224)>>8),(z-224)&255]
A=Path('../group120/GroupUnionMarks.lean').read_text()
match=re.search(r'^def unionMarks : Array CheckedMark := #\[(.*)\]$',A,re.M)
atlas=[int(z) for z in re.findall(r'\bcl(\d+)\b',match[1])]
lo={v:i for i,v in enumerate(atlas)}
def remap(v):
    if v<2 or v>=65536: return v
    a=v-2; l,h=a//3,a%3
    return 2+3*lo[l]+h if l in lo else 262143
entries=hex(sum(remap(v)<<(18*i) for i,v in enumerate(rank)))
rates=[]; ps=[]
for r in P['phase']['200']:
    ts=tokens(r)
    assert all(remap(z)!=262143 for z in ts)
    bb=bytes(v for z in ts for v in enc(i_of[z]))
    b=int.from_bytes(bb,'little')
    j=0;t=[]
    while j<len(bb):
        q=bb[j];j+=1
        if q>=224:
            q=224+256*(q-224)+bb[j];j+=1
        t.append(rank[q])
    assert ts==t
    ps.append(f'  ⟨{len(r["keys"])}, {len(bb)}, {hex(b)}⟩')
    rates.append(len(hex(b)))
assert len(ps)==20 and sum(rates)==4254
base=Path('PackedPhase200Derived.lean').read_text()
a=base.index('def stream'); b=base.index('set_option maxRecDepth',a)
txt=base[:a]+f'def dictionary : CubicRankedWitnessByte.Dictionary := ⟨{len(rank)}, {entries}⟩\n\ndef stream : List Packet := [\n'+',\n'.join(ps)+']\n\n'+base[b:]
txt=(txt.replace('import PackedWholeGrid','import RankedWholeGrid')
    .replace('CubicPackedPhase200Derived','CubicRankedPhase200')
    .replace('CubicPackedWholeGrid','CubicRankedWholeGrid')
    .replace('checkPackets 2944 200 unionMarks stream','checkPackets 2944 200 unionMarks dictionary stream')
    .replace('200 24 unionMarks stream','200 24 unionMarks dictionary stream'))
Path('RankedPhase200.lean').write_text(txt)
print(json.dumps(dict(packets=len(ps),rows=sum(len(r['keys']) for r in P['phase']['200']),hex_payload=sum(rates),
                      shared_dictionary_words=len(rank),phase_remap_dictionary_hex=len(entries),
                      note='generated source only, compile verdict separate'),sort_keys=True))
