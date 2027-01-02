#!/usr/bin/env python3
from pathlib import Path
from collections import Counter
import json,math,re
old=Path('../deeper-0101-grid-survey/coarse-whole/CoarsePackedData.lean').read_text()
base={int(l):int(g) for k,l,g in re.findall(r'^def packed(\d+) : CheckedCache := ⟨(\d+),(\d+),',old,re.M) if l==k}
order=list(map(int,re.findall(r'packed(\d+)',re.search(r'^def atlas : List CheckedCache := \[(.*)\]$',old,re.M)[1])))
assert len(base)==len(order)==24
src=json.loads(Path('prefix-compact-data.json').read_text())
extra={int(k):v for k,v in src['extras'].items()}
allPhases=sorted(map(int,src['phases']))
extMods={l for ls in extra.values() for l in ls}
assert len(extMods)==45
codes={}; law={}; seen=Counter(); frequency=Counter()
for l in extMods|set(base):
 if l not in base:
  g=next(i for i in range(2,l) if len({pow(i,k,l) for k in range(l-1)})==l-1)
 else:g=base[l]
 powT=[pow(g,k,l) for k in range(l-1)]; image={(a**3-a)%l for a in range(l)}
 assert len(powT)==len(set(powT))==l-1
 G=[1,2,3]; n=l-1; steps={h:n//math.gcd(360*h,n) for h in G}
 law[l]=(powT,image,steps,pow(24,-1,l))
for e in allPhases:
 codes[e]=[]
 for l in [*order, *extra.get(e,[])]:
  assert l in law
  assert len(set(order+extra.get(e,[])))==len(order)+len(extra.get(e,[]))
  ps,img,steps,inv=law[l]; n=l-1; w=[0,0,0]; expect=set()
  for a,q in enumerate(ps):
   h=next((h for h,v in steps.items() if a%v==0),0)
   if h and all((ps[(a*(e+360*k))%n]-q)%l not in img for k in range(h)):
    w[h-1]|=1<<(a//steps[h]);expect.add(((q-25)*inv)%l)
  found=set()
  for h,bits in enumerate(w,1):
   while bits:
    bit=bits&-bits; b=bit.bit_length()-1; bits-=bit
    a=steps[h]*b; q=ps[a]
    assert pow(q,360*h,l)==1 and all((pow(q,e+360*k,l)-q)%l not in img for k in range(h))
    found.add(((q-25)*inv)%l); seen['selected_arithmetic_tags']+=1
  assert found==expect
  if any(w):
   codes[e].append([l,*w]); seen['used_rows']+=1
   seen['numeric_hex_payload']+=sum(len(hex(v)) for v in w)
   seen['selected_words_bits']+=sum(v.bit_length() for v in w)
  else:seen['omitted_empty_rows']+=1
  frequency[l]+=1
seen.update({'phases':len(codes),'unique_cache_moduli':len(frequency)})
Path('selected-seed-rows.json').write_text(json.dumps({str(e):r for e,r in codes.items()},sort_keys=True)+'\n')
Path('selected-seed-generation.summary.json').write_text(json.dumps(seen,sort_keys=True)+'\n')
print(json.dumps(seen,sort_keys=True))
lines=['import SelectedSeeds','import FastPeriodicData','namespace CubicSelectedSeedData',
 'open CubicPacked360Fixture CubicFastPeriodicData CubicSelectedSeeds', 'set_option maxRecDepth 100000',
 'set_option maxHeartbeats 500000000','']
for e in (104,136,200,250):
 lines+= [f'def select{e} : List Raw := [']
 lines+= [f'  ⟨{"packed" if l in base else "c"}{l}, {a:#x}, {b:#x}, {c:#x}⟩'+(',' if j+1<len(codes[e]) else '') for j,(l,a,b,c) in enumerate(codes[e])]
 lines+= [']',f'theorem checked{e} : select{e}.all (check 360 {e}) = true := by decide +kernel',f'#print axioms checked{e}']
lines+=['end CubicSelectedSeedData','']
Path('SelectedSeedData.lean').write_text('\n'.join(lines))
