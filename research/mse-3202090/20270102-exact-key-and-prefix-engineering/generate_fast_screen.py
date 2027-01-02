#!/usr/bin/env python3
from pathlib import Path
from collections import Counter
import json,hashlib,math,re,tarfile
base=Path('../deeper-0101-grid-survey')
p=base/'prime-phase-final/full-local-840-reproduction.tar.gz'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='f8c03dae72d375e5df86539a3c02e5289a9b6a664b49c20610ab858a16a3081d'
archive=tarfile.open(p,'r|gz'); extras={}; E=0
for m in archive:
 z=re.search(r'/(?:Group|Greedy|Prime|Mid|Next|Last)Cover(\d+)\.lean$',m.name)
 if not z:continue
 s=archive.extractfile(m).read().decode(); a=re.search(r'^def extras : List Nat := \[([^\]]*)\]',s,re.M)
 if a:extras[int(z[1])]=[int(k) for k in a[1].split(',') if k.strip()]
assert len(extras)==114
hist=Counter(l for ms in extras.values() for l in ms)
assert len(hist)==45
cache=[l for l in sorted(hist)]
root={}; tableau={}; images={}; raw_src=['import CoarsePackedData','', 'namespace CubicFastPeriodicData',
  'open CubicPackedPower CubicSyntheticPeriods','set_option maxRecDepth 100000','set_option maxHeartbeats 200000000','']
payload=0; verifies=0
for l in cache:
 assert l>3 and all(l%d for d in range(2,math.isqrt(l)+1))
 g=next(g for g in range(2,l) if len({pow(g,a,l) for a in range(l-1)})==l-1)
 root[l]=g; inv=pow(24,-1,l); n=l.bit_length()
 P=[pow(g,a,l) for a in range(l-1)]; I={(a*a*a-a)%l for a in range(l)}
 tableau[l]=P;images[l]=I
 W=hex(sum(q<<(n*i) for i,q in enumerate(P))); img=hex(sum(1<<u for u in I));payload+=len(W)+len(img)
 raw_src.extend([f'def p{l} : Nat := {W}',f'def i{l} : Nat := {img}',
    f'def c{l} : CheckedCache := ⟨{l}, {g}, {inv}, {n}, p{l}, i{l}, by decide +kernel, by decide +kernel, by decide +kernel⟩'])
# Compare exact permitted-residue sets using unrelated direct and generator calculations.
for e,ls in sorted(extras.items()):
 for l in ls:
  I=images[l]; pows=tableau[l]; u=pow(24,-1,l)
  one=set();two=set()
  for lane in range(l):
   q=(25+24*lane)%l;w=pow(q,360,l)
   h=next((i for i in (1,2,3) if pow(w,i,l)==1),0)
   if h and all((pow(q,e+360*i,l)-q)%l not in I for i in range(h)):
    one.add(lane)
  for a,q in enumerate(pows):
   values=[i for i in (1,2,3) if a*360*i%(l-1)==0]
   if values and all((pows[a*(e+360*k)%(l-1)]-q)%l not in I for k in range(values[0])):
    two.add(((q-25)*u)%l)
  assert one==two,(e,l,len(one),len(two),list(one^two)[:8]);verifies+=1
for e in (104,136,200):
 raw_src.append('def extra'+str(e)+' : List CheckedCache := ['+', '.join('c'+str(l) for l in extras.get(e,[]))+']')
raw_src.extend(['#print axioms extra136','#print axioms extra200','end CubicFastPeriodicData',''])
Path('FastPeriodicData.lean').write_text('\n'.join(raw_src))
info={'periodic_cache_moduli':len(cache),'modulus_phase_checks':verifies,'candidate_residue_comparisons':sum(l*n for l,n in hist.items()),'numeric_payload_chars':payload,'source_bytes':Path('FastPeriodicData.lean').stat().st_size,'scope':'External independent exact sets; standalone Lean validator and full phase receipts separate.'}
Path('fast-screen-source.summary.json').write_text(json.dumps(info,sort_keys=True)+'\n');print(json.dumps(info,sort_keys=True))
