from pathlib import Path
from collections import Counter
import gzip,hashlib,json

src=Path('normalized-finite-witnesses.v2.json.gz').read_bytes()
assert hashlib.sha256(src).hexdigest()=='e730c011cac2651df826255f640edac436a61387b793ab5d8164b6d082be7102'
d=json.loads(gzip.decompress(src))
def tokens(r):
    x=int(r['encoded11'],16)
    ws=[(x>>(11*i))%2048 for i in range(r['words11'])]
    p=0; out=[]
    while p<len(ws):
        a=ws[p]; p+=1
        if a==2:
            out.append(65536+d['divisors'][ws[p]]); p+=1
        elif a<2: out.append(a)
        else: out.append(2+3*d['moduli'][(a-3)//3]+(a-3)%3)
    return out
f=Counter()
for ps in d['phase'].values():
    for p in ps: f.update(tokens(p))
rank=sorted(f,key=lambda x:(-f[x],x))
assert len(rank)==2066
ii={z:i for i,z in enumerate(rank)}
glob={l:i for i,l in enumerate(d['moduli'])}
def byte(r):
    if r<224:return [r]
    z=r-224;return [224+(z>>8),z&255]
def reindex(v):
    if v<2 or v>=65536:return v
    k=v-2
    return 2+3*glob[k//3]+k%3
dictionary=hex(sum(reindex(v)<<(18*j) for j,v in enumerate(rank)))
phase=[104,200]
markmods=set()
pack={}
for e in phase:
    x=d['phase'][str(e)][0]
    ts=tokens(x)
    markmods.update((v-2)//3 for v in ts if 2<=v<65536)
    b=bytes(k for v in ts for k in byte(ii[v]))
    p=0; restored=[]
    while p<len(b):
        k=b[p];p+=1
        if k>=224:k=224+256*(k-224)+b[p];p+=1
        restored.append(rank[k])
    assert restored==ts
    pack[e]=(len(x['keys']),len(b),hex(int.from_bytes(b,'little')))
assert all(n==64 for n,_,_ in pack.values())
lines=['import RankedWitnessByte','import CanonicalCubicMarks','import GroupCert200_0','import CoarseInputs','',
       'namespace CubicSharedRankedAtlasPilot',
       'open CubicRankedWitnessByte CubicCanonicalCubicMarks CubicCompactTail',
       f'def dictionary : Dictionary := ⟨{len(rank)}, {dictionary}⟩','']
total=0
for l in sorted(markmods):
    v={(i*i*i-i)%l for i in range(l)}
    raw=hex(((1<<l)-1)^sum(1<<a for a in v))
    total+=len(raw)
    lines += [f'def mask{l} : Nat := {raw}',
               'set_option maxRecDepth 52000 in','set_option maxHeartbeats 70000000 in',
               f'theorem eq{l} : mask{l} = canonicalWord {l} := by decide +kernel',
               f'def mark{l} : CheckedMark := ⟨{l}, .bits mask{l}, readyLiteral {l} mask{l} (by decide) eq{l}⟩','']
lines += ['def byIndex : Nat → CheckedMark']
lines += [f'  | {glob[l]} => mark{l}' for l in sorted(markmods)]
lines += ['  | _ => checked 2 (by decide)','', 'def atlas : Array CheckedMark := (List.range 544).toArray.map byIndex','']
for e,keys in [(104,'CubicPhase104mod360.keys0'),(200,'GroupCoarse200.ks0')]:
    n,size,bits=pack[e]
    lines += ['set_option maxRecDepth 100000 in','set_option maxHeartbeats 150000000 in',
              f'theorem packet{e} : check 2944 {e} atlas dictionary {keys} {size} {bits} = true := by decide +kernel',
              f'#print axioms packet{e}','']
out='\n'.join(lines+['end CubicSharedRankedAtlasPilot',''])
Path('SharedRankedAtlasTwoPackets.lean').write_text(out)
summary=dict(packets=len(pack),rows=sum(z[0] for z in pack.values()),phases=phase,
             literal_mask_moduli=len(markmods),smallest_used_modulus=min(markmods),
             largest_used_modulus=max(markmods),literal_mask_hex_total=total,full_atlas_index_count=544,
             full_rank_dictionary_hex_bytes=len(dictionary),
             scope='Only two 64-row packets; non-used canonical mask slots are not verified or populated in this pilot.')
Path('shared-ranked-atlas-two-packets.generation.json').write_text(json.dumps(summary,sort_keys=True)+'\n')
print(json.dumps(summary,sort_keys=True))
