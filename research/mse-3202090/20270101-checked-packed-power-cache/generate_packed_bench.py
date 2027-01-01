from pathlib import Path
import json
bench=[json.loads(z) for z in Path('generator.actual.log').read_text().splitlines()]
mods=sorted(set(l for a in bench for l in a['moduli']))
s=['import PackedPower','namespace CubicPackedFixture','open CubicPackedPower CubicSyntheticPeriods',
   'set_option maxRecDepth 26000','set_option maxHeartbeats 24000000']
for l in mods:
 g=next(g for g in range(2,l) if len({pow(g,k,l) for k in range(l-1)})==l-1)
 b=(l-1).bit_length()
 w=sum(pow(g,k,l)<<(b*k) for k in range(l-1))
 I=sum(1<<r for r in {(a**3-a)%l for a in range(l)})
 s += [f'def data{l} : Nat := {hex(w)}',f'def image{l} : Nat := {hex(I)}',
       f'theorem ready{l} : wordCheck {l} {g} {b} data{l}=true := by decide +kernel',
       f'theorem imageOK{l} : image{l}=cubicImage {l} := by decide +kernel',
       f'def field{l} : CheckedCache := ⟨{l},{g},{pow(24,-1,l)},{b},data{l},image{l},by decide +kernel,ready{l},imageOK{l}⟩',
       f'#print axioms ready{l}',f'#print axioms imageOK{l}']
s+=['end CubicPackedFixture','']
Path('PackedFixture.lean').write_text('\n'.join(s))
for a in bench:
 d,e,w,J=(a[x] for x in ('D','phase','width','J'))
 m=','.join('field'+str(l) for l in a['moduli'])
 n=f'PackedBench{d}w{w}'
 Path(n+'.lean').write_text(f'''import PackedFixture
namespace {n}
open CubicPackedPower CubicPackedFixture
set_option maxRecDepth 48000
set_option maxHeartbeats 65000000
theorem same_mask_checksum : packedListMask {d} {J} {w} {e} [{m}] % {a['hash_mod']}={a['hash']} := by decide +kernel
#print axioms same_mask_checksum
end {n}
''')
