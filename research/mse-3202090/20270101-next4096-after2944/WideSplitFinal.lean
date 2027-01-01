import Slice00
import Slice01
import Slice02
import Slice03
import Slice04
import Slice05
import Slice06
import Slice07
import Slice08
import Slice09
namespace CubicGridPost2944
open CubicInitPhaseBlock CubicWidePhaseSplit
def slices : List (Done 2944 12 factorSeeds periods) := [verified0,verified1,verified2,verified3,verified4,sliceCertified5,sliceCertified6,sliceCertified7,sliceCertified8,sliceCertified9]
theorem slice_list : slices.flatMap Done.phases=exponentPhases := by decide +kernel
theorem absolute_range (p m j : Nat) (lo : 2944≤j) (hi : j<7040)
    (he : m%6=2∨m%6=4) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  let a := j-2944
  have ja : 2944+a=j := by omega
  have q : qAt 2944 a=25+24*j := by unfold qAt; rw [ja]
  have hp' : NoFactors (qAt 2944 a) := q.symm ▸ hp
  have hm : m%120∈exponentPhases := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
    rw [Nat.mod_mod_of_dvd _ (show 6∣120 by decide)]
    exact decide_eq_true he
  rw [←q]
  apply split_closed p m 2944 12 a factorSeeds periods slices (by omega) hp'
  rwa [slice_list]
#print axioms slice_list
#print axioms absolute_range
end CubicGridPost2944
