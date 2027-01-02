#!/usr/bin/env python3
"""Emit ordinary numeric Lean data from the archived finite witnesses; no external verdict is trusted."""
from pathlib import Path
from collections import Counter
from functools import cache
import gzip,hashlib,json,math

root=Path('../deeper-0101-grid-survey/official-stock-feasibility')
a=(root/'normalized-finite-witnesses.v2.json.gz').read_bytes()
assert hashlib.sha256(a).hexdigest()=='e730c011cac2651df826255f640edac436a61387b793ab5d8164b6d082be7102'
D=json.loads(gzip.decompress(a))
MODS=D['moduli']; assert len(MODS)==544 and sorted(set(MODS))==MODS
idx={l:i for i,l in enumerate(MODS)}
def interpret(p):
    x=int(p['encoded11'],16); out=[]; at=0
    while at<p['words11']:
        s=(x>>(11*at))&2047; at+=1
        if s==2:
            out.append(65536+D['divisors'][(x>>(11*at))&2047]); at+=1
        elif s<2: out.append(s)
        else: out.append(2+3*MODS[(s-3)//3]+(s-3)%3)
    return out
allp={int(e):[(p,interpret(p)) for p in ps] for e,ps in D['phase'].items()}
freq=Counter(t for ps in allp.values() for _,ts in ps for t in ts)
rank=sorted(freq,key=lambda v:(-freq[v],v)); assert len(rank)==2066
rankof={t:i for i,t in enumerate(rank)}
assert set(MODS)=={(t-2)//3 for t in rank if 2<=t<65536}
def code(i):
    return [i] if i<224 else [224+((i-224)>>8),(i-224)&255]
def remap(t):
    if t<2 or t>=65536:return t
    return 2+3*idx[(t-2)//3]+(t-2)%3
word=hex(sum(remap(t)<<(18*i) for i,t in enumerate(rank)))
assert len(word)==9299
assert all(((int(word,16)>>(18*i))&262143)==remap(t) for i,t in enumerate(rank))
def bitmap(l):
    image={(x*x*x-x)%l for x in range(l)}
    image2={((x+1)*x*(x-1))%l for x in range(l)}
    assert image==image2
    return ((1<<l)-1)^sum(1<<r for r in image)
marks={l:hex(bitmap(l)) for l in MODS}
assert sum(map(len,marks.values()))==327478
src=['import RankedWitnessByte','import CanonicalCubicMarks','', 'namespace CubicFullRankedAtlas',
  'open CubicCompactTail CubicCanonicalCubicMarks CubicRankedWitnessByte',
  'set_option maxRecDepth 100000','set_option maxHeartbeats 150000000','',
  'def literal (l word : Nat) (hl : 1 < l) (heq : word = canonicalWord l) : CheckedMark :=',
  '  ⟨l, .bits word, readyLiteral l word hl heq⟩','',
  f'def dictionary : Dictionary := ⟨{len(rank)}, {word}⟩','']
for l,m in marks.items(): src.append(f'def m{l} : CheckedMark := literal {l} {m} (by decide) (by decide +kernel)')
src+=['','def full : Array CheckedMark := #[']
for i in range(0,len(MODS),16): src.append('  '+', '.join('m'+str(l) for l in MODS[i:i+16])+(',' if i+16<len(MODS) else ''))
src+= [']','','theorem count : full.size = 544 := by decide +kernel',
  'theorem firstLast : (full[0]?.map CheckedMark.ell, full[543]?.map CheckedMark.ell) = (some '+str(MODS[0])+', some '+str(MODS[-1])+') := by decide +kernel',
  '#print axioms full','#print axioms count','#print axioms firstLast','end CubicFullRankedAtlas','']
Path('FullRankedAtlas.lean').write_text('\n'.join(src))

def payload(ps):
    terms=[]; hexBytes=0; rows=0
    for p,ts in ps:
        b=bytes(v for t in ts for v in code(rankof[t])); v=int.from_bytes(b,'little'); h=hex(v)
        old=v.to_bytes(len(b),'little'); assert b==old
        v2=[]; i=0
        while i<len(old):
            s=old[i];i+=1
            if s>=224: s=224+256*(s-224)+old[i];i+=1
            v2.append(rank[s])
        assert v2==ts
        rows+=len(p['keys']); hexBytes+=len(h)
        terms.append(f'  ⟨{len(p["keys"])}, {len(b)}, {h}⟩')
    return ',\n'.join(terms),rows,hexBytes

checks={104:('CoarseInputs','CoarsePacked','CubicBalancedCover.packedLive 2944 8554514 360 104 CubicPhase104mod360.smallSeeds CubicPacked360Fixture.atlas','CubicBalancedCover.survivor p m 2944 8554514 360 104 i CubicPhase104mod360.smallSeeds CubicPacked360Fixture.atlas hi phase hp H'),
 136:('FullPrimeScreen','NextCover136','CubicSavedPrimeScreen.screened 2944 8554514 360 136 CubicPrimeStrips.primeScreenFull CubicPacked360Fixture.atlas NextCoarse136.extras','CubicSavedPrimeScreen.screened_keeps p m 2944 8554514 360 136 i CubicPrimeStrips.primeScreenFull CubicPacked360Fixture.atlas NextCoarse136.extras hi phase hp H'),
 200:('GroupBands','CoarsePackedData','CubicAugmentedCover.augmented 2944 8554514 360 200 CubicGroupFactorData.groups601 CubicPacked360Fixture.atlas [151,101,433,163,71,193,127,211,29,131,313,281,337,577,199]', 'CubicAugmentedCover.retained p m 2944 8554514 360 200 i CubicGroupFactorData.groups601 CubicPacked360Fixture.atlas [151,101,433,163,71,193,127,211,29,131,313,281,337,577,199] hi phase hp H')}
measure={}
for e,ps in sorted(allp.items()):
    t,n,b=payload(ps); measure[e]=(n,len(ps),b)
    if e not in checks: continue
    s1,s2,live,keep=checks[e]
    source=f'''import FullRankedAtlas
import RankedWholeGrid
import CoarsePackedData
import PrefixEntire2944
import {s1}
import {s2}

namespace CubicCompleteRanked{e}
open CubicFullRankedAtlas CubicRankedWholeGrid CubicFiniteSparseKeys CubicInitPhaseBlock
set_option maxRecDepth 100000
set_option maxHeartbeats 900000000

def stream : List Packet := [
{t}]

def live : Nat := {live}

def keys : List Nat := positions 24 live

set_option profiler true in
theorem checked : checkPackets 2944 {e} full dictionary stream keys = true := by decide +kernel

theorem keyRetained (p m i : Nat) (hi : i < 8554514) (phase : m % 360 = {e})
    (hp : NoFactors (qAt 2944 i)) (H : p^3+qAt 2944 i=(qAt 2944 i)^m+p) :
    i ∈ keys := by
  apply (mem_positions 24 live i).mpr
  refine ⟨by omega,?_⟩
  exact {keep}

theorem wholePhase (p m j : Nat) (hj : j < 8557458) (phase : m % 360 = {e})
    (hp : NoFactors (25+24*j)) : p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases small : j < 2944
  · have fm : m % 6 = {e} % 6 := by rw [←phase,Nat.mod_mod_of_dvd m (show 6∣360 by decide)]
    exact CubicCompletePrefix.first2944 p m j small (by omega) hp
  · let i := j-2944
    have z : qAt 2944 i = 25+24*j := by unfold qAt; omega
    rw [←z] at hp ⊢
    intro H
    exact packets_sound 2944 {e} full dictionary stream keys checked i p m
      (keyRetained p m i (by omega) phase hp H) phase hp H

#print axioms checked
#print axioms wholePhase
end CubicCompleteRanked{e}
'''
    Path(f'CompleteRanked{e}.lean').write_text(source)
    extracted=f'''import {s1}
import {s2}
import CoarsePackedData
import LiveSparseKeys
namespace CubicRankedKeyCost{e}
open CubicFiniteSparseKeys
set_option maxRecDepth 100000
set_option maxHeartbeats 900000000
set_option profiler true in
theorem count : (positions 24 ({live})).length = {n} := by decide +kernel
#print axioms count
end CubicRankedKeyCost{e}
'''
    Path(f'RankedKeyCost{e}.lean').write_text(extracted)
assert sum(n for n,_,_ in measure.values())==284609
assert sum(k for _,k,_ in measure.values())==4508
assert sum(b for _,_,b in measure.values())==1124010
symbols=sum(freq.values()); entropy=sum(-x*math.log2(x/symbols) for x in freq.values())/symbols
summary=dict(atlas=len(MODS), mask_bits=sum(MODS), mask_bytes=sum(map(len,marks.values())), atlas_source_bytes=Path('FullRankedAtlas.lean').stat().st_size,
            dictionary_bytes=len(word),ranked_symbols=symbols,ranked_entropy_bits=entropy, phases=len(measure),counts=measure,
            scope='Numeric source generation and exact Python roundtrip; actual Lean receipts are separate.')
Path('atlas-and-witness-layout.json').write_text(json.dumps(summary,sort_keys=True)+'\n')
print(json.dumps(summary,sort_keys=True))
