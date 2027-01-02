import CoarseRules0
import CoarseRules1
import CoarseRules2
import CoarseRules3
import CoarseRules4
import CoarseRules5
import CoarseRules6
import CoarseCandidates
import PrefixEntire2944
namespace CubicPhase104mod360
open CubicSevenFinePhases CubicInitPhaseBlock
def batches : List (CheckedCoarse 2944 104) := [batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9,batch10,batch11,batch12,batch13,batch14,batch15,batch16,batch17,batch18,batch19,batch20,batch21,batch22,batch23,batch24,batch25,batch26,batch27,batch28,batch29,batch30,batch31,batch32,batch33,batch34]

theorem coarse_remaining (p m j : Nat) (lo : 2944≤j) (hi : j<8557458)
    (hm : m%360=104) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  let i := j-2944
  have ji : 2944+i=j := by omega
  have eq : qAt 2944 i=25+24*j := by unfold qAt; rw [ji]
  have xp : NoFactors (qAt 2944 i) := eq.symm ▸ hp
  have cover : coarseCandidates 2944 8554514 24 104 smallSeeds firstModuli=batches.flatMap CheckedCoarse.keys := by
    change coarseCandidates 2944 8554514 24 104 smallSeeds firstModuli=expected
    exact exactCoarseCandidates
  rw [←eq]
  exact coarse_phase_closed 2944 8554514 24 104 i p m smallSeeds firstModuli batches
    (by decide) (by omega) hm xp cover

theorem coarse_entire_grid (p m j : Nat) (hj : j<8557458)
    (hm : m%360=104) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  by_cases h : j<2944
  · have md : m%6=104%6 := by rw [←hm,Nat.mod_mod_of_dvd m (show 6∣360 by decide)]
    exact CubicCompletePrefix.first2944 p m j h (by omega) hp
  · exact coarse_remaining p m j (by omega) hj hm hp
#print axioms coarse_remaining
#print axioms coarse_entire_grid
end CubicPhase104mod360
