#!/usr/bin/env python3
"""Independent arithmetic, and source-payload packing only (no Lean verdict)."""
from collections import Counter
from functools import cache
from pathlib import Path
import gzip,hashlib,json,re,tarfile,time

start=time.monotonic()
pkg=Path('normalized-finite-witnesses.v2.json.gz').read_bytes()
assert hashlib.sha256(pkg).hexdigest()=='e730c011cac2651df826255f640edac436a61387b793ab5d8164b6d082be7102'
d=json.loads(gzip.decompress(pkg))
all_counts=Counter()
needed=set()
packets=[]
def interpret(words,i,level=0):
    u=words[i];i+=1
    if u==0:
        assert level==0
        cells=[]
        for b in range(7):
            x,i=interpret(words,i,1); cells.append(x[0])
            assert len(x)==1
        return [0]+cells,i
    if u==1:
        assert level==1
        return [1],i
    if u==2:
        assert level==0
        return [65536+d['divisors'][words[i]]],i+1
    z=u-3; assert 0<=z<3*len(d['moduli'])
    return [2+3*d['moduli'][z//3]+z%3],i

for E,ps in d['phase'].items():
    e=int(E)
    for row in ps:
        x=int(row['encoded11'],16)
        words=[(x>>(11*i))%2048 for i in range(row['words11'])]
        tokens=[]; i=0
        for j in row['keys']:
            z,i=interpret(words,i)
            if z[0]==0:
                for b,t in enumerate(z[1:]):
                    if t==1: needed.add((e+360*b,25+24*(d['J']+j)))
            tokens.extend(z)
        assert i==len(words)
        all_counts.update(tokens)
        packets.append((e,tokens))
assert len(needed)==all_counts[1]==1023
assert all_counts[0]==32628
assert len(all_counts)<224+32*256
index=sorted(all_counts,key=lambda z:(-all_counts[z],z))
idx={v:i for i,v in enumerate(index)}
assert idx[0]<224 and idx[1]<224
def encode(z):
    if z<224: return [z]
    z-=224; return [224+(z>>8),z&255]
ranked=Counter()
for e,ts in packets:
    bb=bytes(u for t in ts for u in encode(idx[t]))
    v=int.from_bytes(bb,'little')
    bb2=v.to_bytes(len(bb),'little')
    assert bb2==bb
    got=[]; j=0
    while j<len(bb2):
        z=bb2[j];j+=1
        if z>=224:
            z=224+256*(z-224)+bb2[j];j+=1
        got.append(index[z])
    assert got==ts
    ranked['tokens']+=len(ts)
    ranked['word_bytes']+=len(bb)
    ranked['hex_literal_bytes']+=len(hex(v))
    if e==200:
        ranked['e200_hex_literal_bytes']+=len(hex(v))
ranked['dictionary_one_packed_hex_bytes']=len(hex(sum(v<<(18*i) for i,v in enumerate(index))))
assert max(index)<2**18

path=Path('../prime-phase-final/full-local-840-reproduction.tar.gz')
assert hashlib.sha256(path.read_bytes()).hexdigest()=='f8c03dae72d375e5df86539a3c02e5289a9b6a664b49c20610ab858a16a3081d'
src={}
with tarfile.open(path,'r|gz') as t:
    for f in t:
        m=re.search(r'/((?:TailMarks|TailPacket)\w*)\.lean$',f.name)
        if m and f.isfile():
            assert m[1] not in src
            src[m[1]]=t.extractfile(f).read().decode()
atlas_search=re.search(r'^def allMarks : Array CheckedMark := #\[(.*)\]$',src['TailMarksJoin'],re.M)
assert atlas_search
atlas=[int(k) for k in re.findall(r'\bready(\d+)\b',atlas_search[1])]
assert len(set(atlas))==len(atlas)==178
bits={}
for n in range(18):
    a=src[f'TailMarks{n:02}']
    for k,v in re.findall(r'^def m(\d+) : Marks := \.bits (0x[0-9a-f]+)$',a,re.M):
        l=int(k)
        assert l not in bits
        bits[l]=int(v,16)
    for k,v in re.findall(r'^def m(\d+) : Marks := \.listed \[([^\]]*)\]$',a,re.M):
        l=int(k); values=[int(x) for x in v.split(',') if x.strip()]
        assert l not in bits and len(set(values))==len(values) and all(0<=x<l for x in values)
        bits[l]=sum(1<<x for x in values)
assert set(bits)==set(atlas)
@cache
def image(l):
    return {(x*x*x-x)%l for x in range(l)}
for l,bit in bits.items():
    assert bit.bit_length()<=l
    assert all(not ((bit>>s)&1) for s in image(l)),l
seen=set(); branches=0; lifted=0
for i in range(16):
    s=src[f'TailPacket{i:02}']
    rows=re.findall(r'⟨(\d+),(\d+),(\d+),#\[([^\]]*)\]⟩',s)
    assert len(rows)==64,(i,len(rows))
    for q,e,g,ss in rows:
        q,e,g=map(int,(q,e,g))
        assert 0<=e<2520 and 0<g and (e,q) not in seen
        seen.add((e,q))
        shots=re.findall(r'⟨(\d+),(\d+)⟩',ss)
        assert len(shots)==g and re.sub(r'⟨\d+,\d+⟩','',ss).replace(',','').strip()==''
        for b,(u,h) in enumerate(shots):
            l=atlas[int(u)];h=int(h)
            assert h>0 and h%g==0 and pow(q,2520*h,l)==1,(i,q,e,g,b,l,h)
            for j in range(h//g):
                a=(pow(q,e+2520*(b+g*j),l)-q)%l
                assert a not in image(l) and ((bits[l]>>a)&1)==1,(i,q,e,b,l,h,j)
                lifted+=1
            branches+=1
assert needed<=seen and len(seen)==1024, (list(needed-seen)[:4],len(seen))
prefix_only=sorted(seen-needed)
assert len(prefix_only)==1 and all(q<25+24*d['J'] for e,q in prefix_only),prefix_only
r=dict(phase_bins=len(d['phase']),exceptional_pairs=len(seen),needed_for_coarse_grid=len(needed),prefix_only_pair=prefix_only,exceptional_modulus_tables=len(bits),
       exceptional_branches=branches,exceptional_lifts=lifted,ranked_symbols=len(index),
       old_varbyte_hex_bytes=1382693,ranked=ranked,elapsed=time.monotonic()-start,
       scope='Independently recomputes arithmetic witnesses and exact packet round-trips, not new end-to-end Lean or stock acceptance.')
Path('ranked-bytes-exceptional-tails.summary.json').write_text(json.dumps(r,sort_keys=True)+'\n')
print(json.dumps(r,sort_keys=True))
