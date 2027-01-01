import json
from pathlib import Path
T=json.loads(Path('../whole_phase_candidate.json').read_text())
J,W,e,K=T['J'],T['W'],T['phase'],24
assert (J,W,e,T['D'],len(T['candidates']))==(2944,8554514,2480,2520,1031)
assert T['candidates']==[r[0] for r in T['certs']]
buckets=[T['certs'][i:i+64] for i in range(0,len(T['certs']),64)]
seeds=",".join(f"⟨{d},{r}⟩" for d,r in T['small_factor_seeds'])
a=['import OneWholePhase','namespace CubicPhase2480','open CubicPeriodicComposite CubicOneWholePhase CubicCompactTail',
   'set_option maxRecDepth 30000','set_option maxHeartbeats 15000000',
   f'def smallSeeds : List FactorSeed := [{seeds}]',f'def firstModuli : List Nat := {T["initial_moduli"]}']
for i,v in enumerate(buckets):
    a += [f'def keys{i} : List Nat := '+str([z[0] for z in v])]
keys=','.join(f'keys{i}' for i in range(len(buckets)))
a += [f'def expected : List Nat := [{keys}].flatMap id','end CubicPhase2480','']
Path('WholeInputs.lean').write_text('\n'.join(a))
a=['import OneWholePhase','namespace CubicPhase2480','open CubicForbiddenGroupBit CubicCompactTail',
   'set_option maxRecDepth 22000','set_option maxHeartbeats 15000000']
idxs={}
for i,(l,ys) in enumerate(T['marks']):
    idxs[l]=i
    fmt='.bits '+hex(sum(1<<v for v in ys)) if len(ys)>=3 else '.listed '+str(ys)
    a += [f'def masks{l} : Marks := {fmt}',
          f'theorem maskOK{l} : readyCompact {l} masks{l}=true := by decide +kernel',
          f'def mark{l} : CheckedMark := ⟨{l},masks{l},maskOK{l}⟩',
          f'#print axioms maskOK{l}']
a += ['def marks2480 : Array CheckedMark := #['+','.join(f'mark{l}' for l in idxs)+']','end CubicPhase2480','']
Path('WholeMarks.lean').write_text('\n'.join(a))
for i,v in enumerate(buckets):
    ds=[]
    for _,kind,l,h in v:
        if kind=='period': ds.append(f'.period {idxs[l]} {h}')
        elif kind=='factor': ds.append(f'.factor {l}')
        elif kind=='tail': ds.append('.tail')
        else: raise ValueError(kind)
    body=f'''import WholeInputs
import WholeMarks
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 25000
set_option maxHeartbeats 20000000
def decisions{i} : List Decision := [{','.join(ds)}]
theorem good{i} : checked {J} {e} marks2480 keys{i} decisions{i}=true := by decide +kernel
def batch{i} : CheckedBatch {J} {e} := pack {J} {e} marks2480 keys{i} decisions{i} good{i}
#print axioms good{i}
end CubicPhase2480
'''
    Path(f'WholeRule{i:02}.lean').write_text(body)
Path('WholeCandidates.lean').write_text(f'''import WholeInputs
namespace CubicPhase2480
open CubicOneWholePhase
set_option maxRecDepth 60000
set_option maxHeartbeats 95000000
theorem exactCandidates :
    phaseCandidates {J} {W} {K} {e} smallSeeds firstModuli=expected := by decide +kernel
theorem exactly1031 : expected.length=1031 := by decide +kernel
#print axioms exactCandidates
#print axioms exactly1031
end CubicPhase2480
''')
batches=','.join(f'batch{i}' for i in range(len(buckets)))
x='\n'.join(f'import WholeRule{i:02}' for i in range(len(buckets)))+'\n'
x+='''import WholeCandidates
namespace CubicPhase2480
open CubicOneWholePhase CubicInitPhaseBlock
'''
x+=f'def batches : List (CheckedBatch {J} {e}) := [{batches}]\n'
x+=f'''
theorem phase_remaining (p m j : Nat) (lo : {J}≤j) (hi : j<{J+W})
    (hm : m%2520={e}) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  let i := j-{J}
  have ji : {J}+i=j := by omega
  have eq : qAt {J} i=25+24*j := by unfold qAt; rw [ji]
  have xp : NoFactors (qAt {J} i) := eq.symm ▸ hp
  have cover : phaseCandidates {J} {W} {K} {e} smallSeeds firstModuli=batches.flatMap CheckedBatch.keys := by
    change phaseCandidates {J} {W} {K} {e} smallSeeds firstModuli=expected
    exact exactCandidates
  rw [←eq]
  exact whole_phase_closed {J} {W} {K} {e} i p m smallSeeds firstModuli batches
    (by decide) (by omega) hm xp cover
#print axioms phase_remaining
end CubicPhase2480
'''
Path('WholeTerminal.lean').write_text(x)
Path('WholePrefixJoin.lean').write_text(f'''import WholeTerminal
import PrefixEntire2944
namespace CubicPhase2480
open CubicInitPhaseBlock
theorem phase_entire_grid (p m j : Nat) (hj : j<8557458)
    (hm : m%2520={e}) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases h : j<2944
  · have md : m%6={e}%6 := by rw [←hm,Nat.mod_mod_of_dvd m (show 6∣2520 by decide)]
    exact CubicCompletePrefix.first2944 p m j h (by omega) hp
  · exact phase_remaining p m j (by omega) hj hm hp
#print axioms phase_entire_grid
end CubicPhase2480
''')
