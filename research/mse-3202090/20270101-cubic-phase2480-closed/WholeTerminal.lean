import WholeRule00
import WholeRule01
import WholeRule02
import WholeRule03
import WholeRule04
import WholeRule05
import WholeRule06
import WholeRule07
import WholeRule08
import WholeRule09
import WholeRule10
import WholeRule11
import WholeRule12
import WholeRule13
import WholeRule14
import WholeRule15
import WholeRule16
import WholeCandidates
namespace CubicPhase2480
open CubicOneWholePhase CubicInitPhaseBlock
def batches : List (CheckedBatch 2944 2480) := [batch0,batch1,batch2,batch3,batch4,batch5,batch6,batch7,batch8,batch9,batch10,batch11,batch12,batch13,batch14,batch15,batch16]

theorem phase_remaining (p m j : Nat) (lo : 2944≤j) (hi : j<8557458)
    (hm : m%2520=2480) (hp : NoFactors (25+24*j)) :
    p^3+(25+24*j)≠(25+24*j)^m+p := by
  let i := j-2944
  have ji : 2944+i=j := by omega
  have eq : qAt 2944 i=25+24*j := by unfold qAt; rw [ji]
  have xp : NoFactors (qAt 2944 i) := eq.symm ▸ hp
  have cover : phaseCandidates 2944 8554514 24 2480 smallSeeds firstModuli=batches.flatMap CheckedBatch.keys := by
    change phaseCandidates 2944 8554514 24 2480 smallSeeds firstModuli=expected
    exact exactCandidates
  rw [←eq]
  exact whole_phase_closed 2944 8554514 24 2480 i p m smallSeeds firstModuli batches
    (by decide) (by omega) hm xp cover
#print axioms phase_remaining
end CubicPhase2480
