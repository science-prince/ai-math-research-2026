import json
from pathlib import Path
T=json.loads(Path('../whole_coarse_candidate.json').read_text())
J,W,N,e,K=T['J'],T['W'],T['D'],T['phase'],24
assert (J,W,N,e,len(T['candidates']))==(2944,8554514,360,104,2177)
assert T['candidates']==[r[0] for r in T['rules']]
buckets=[T['rules'][i:i+64] for i in range(0,len(T['rules']),64)]
assert len(buckets)==35
seeds=','.join(f'⟨{d},{r}⟩' for d,r in T['small_factor_seeds'])
a=['import SevenFinePhases','namespace CubicPhase104mod360','open CubicPeriodicComposite CubicSevenFinePhases CubicCompactTail',
   'set_option maxRecDepth 32000','set_option maxHeartbeats 16000000',
   f'def smallSeeds : List FactorSeed := [{seeds}]',f'def firstModuli : List Nat := {T["initial_moduli"]}']
for i,v in enumerate(buckets): a += [f'def keys{i} : List Nat := '+str([z[0] for z in v])]
keys=','.join(f'keys{i}' for i in range(len(buckets)))
a += [f'def expected : List Nat := [{keys}].flatMap id','end CubicPhase104mod360','']
Path('CoarseInputs.lean').write_text('\n'.join(a))
a=['import Frobenius','import CompactTail','namespace CubicPhase104mod360',
   'open CubicFrobenius CubicForbiddenGroupBit CubicCompactTail',
   'set_option maxRecDepth 22000','set_option maxHeartbeats 15000000']
idxs={}
for i,(l,ys) in enumerate(T['marks']):
    idxs[l]=i
    a += [f'def residueList{l} : List Nat := {ys}',
          f'theorem maskOK{l} : readyCompact {l} (.listed residueList{l})=true :=',
          f'  ready_by_resultant {l} residueList{l} (by norm_num) (by decide +kernel)',
          f'def mark{l} : CheckedMark := ⟨{l},.listed residueList{l},maskOK{l}⟩',
          f'#print axioms maskOK{l}']
a += ['def marks104 : Array CheckedMark := #['+','.join(f'mark{l}' for l in idxs)+']','end CubicPhase104mod360','']
Path('CoarseMarks.lean').write_text('\n'.join(a))
for group in range(7):
 a=['import CoarseInputs','import CoarseMarks','namespace CubicPhase104mod360','open CubicSevenFinePhases CubicOneWholePhase',
    'set_option maxRecDepth 30000','set_option maxHeartbeats 21000000']
 for i in range(group*5,group*5+5):
    ds=[]
    for _,kind,*xs in buckets[i]:
        if kind=='factor': ds.append(f'.factor {xs[0]}')
        elif kind=='direct': ds.append(f'.direct {idxs[xs[0]]} {xs[1]}')
        elif kind=='refined':
            args=[]
            for sub,*ys in xs[0]:
                args.append('.tail' if sub=='tail' else f'.period {idxs[ys[0]]} {ys[1]}')
            assert len(args)==7
            ds.append('.refine7 #['+','.join(args)+']')
        else: raise ValueError(kind)
    a += [f'def decisions{i} : List Decision360 := [{" ,".join(ds)}]',
          f'theorem good{i} : checked360 {J} {e} marks104 keys{i} decisions{i}=true := by decide +kernel',
          f'def batch{i} : CheckedCoarse {J} {e} := pack360 {J} {e} marks104 keys{i} decisions{i} good{i}',
          f'#print axioms good{i}']
 Path(f'CoarseRules{group}.lean').write_text('\n'.join(a+['end CubicPhase104mod360','']))
Path('CoarseCandidates.lean').write_text(f'''import CoarseInputs
namespace CubicPhase104mod360
open CubicSevenFinePhases
set_option maxRecDepth 62000
set_option maxHeartbeats 100000000
theorem exactCoarseCandidates :
    coarseCandidates {J} {W} {K} {e} smallSeeds firstModuli=expected := by decide +kernel
theorem exactly2177 : expected.length=2177 := by decide +kernel
#print axioms exactCoarseCandidates
#print axioms exactly2177
end CubicPhase104mod360
''')
batches=','.join(f'batch{i}' for i in range(len(buckets)))
x='\n'.join(f'import CoarseRules{i}' for i in range(7))+'\n'
x+='''import CoarseCandidates
import PrefixEntire2944
namespace CubicPhase104mod360
open CubicSevenFinePhases CubicInitPhaseBlock
'''
x+=f'def batches : List (CheckedCoarse {J} {e}) := [{batches}]\n'
x+=f'''
theorem coarse_remaining (p m j : Nat) (lo : {J}≤j) (hi : j<{J+W})
    (hm : m%360={e}) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  let i := j-{J}
  have ji : {J}+i=j := by omega
  have eq : qAt {J} i=25+24*j := by unfold qAt; rw [ji]
  have xp : NoFactors (qAt {J} i) := eq.symm ▸ hp
  have cover : coarseCandidates {J} {W} {K} {e} smallSeeds firstModuli=batches.flatMap CheckedCoarse.keys := by
    change coarseCandidates {J} {W} {K} {e} smallSeeds firstModuli=expected
    exact exactCoarseCandidates
  rw [←eq]
  exact coarse_phase_closed {J} {W} {K} {e} i p m smallSeeds firstModuli batches
    (by decide) (by omega) hm xp cover

theorem coarse_entire_grid (p m j : Nat) (hj : j<8557458)
    (hm : m%360={e}) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases h : j<2944
  · have md : m%6={e}%6 := by rw [←hm,Nat.mod_mod_of_dvd m (show 6∣360 by decide)]
    exact CubicCompletePrefix.first2944 p m j h (by omega) hp
  · exact coarse_remaining p m j (by omega) hj hm hp
#print axioms coarse_remaining
#print axioms coarse_entire_grid
end CubicPhase104mod360
'''
Path('CoarseTerminal.lean').write_text(x)
Path('CoarseUnbounded.lean').write_text(f'''import CoarseTerminal
import RemainingH1
namespace CubicPhase104mod360
theorem no_even_cubic_104mod360 (p q m : ℕ) (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (qp : q<p) (phase : m%360={e}) :
    p^3≠q^m+(p-q) := by
  intro eqn
  have m0 : m%360≤m := Nat.mod_le _ _
  have hm : 14≤m := by omega
  have ev : m%2=0 := by
    rw [←Nat.mod_mod_of_dvd m (show 2∣360 by decide),phase]
  obtain ⟨j,hj⟩ := DeeperExactCubicH1.even_base_grid hq op oq qp ev eqn
  have upper := Cubic590FullAnalytic.q_upper_even_590 p q m hp hq oq qp hm ev eqn
  have bound : j<8557458 := by omega
  have pn : CubicInitPhaseBlock.NoFactors (25+24*j) :=
    CubicRemainingH1.prime_noFactors _ (hj ▸ hq)
  apply coarse_entire_grid p m j bound phase pn
  rw [←hj]
  omega
#print axioms no_even_cubic_104mod360
end CubicPhase104mod360
''')
