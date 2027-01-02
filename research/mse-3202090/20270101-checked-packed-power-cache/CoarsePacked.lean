import PackedPower
import SevenFinePhases

namespace CubicPackedCoarse
open CubicPackedPower CubicInitSparseLanes CubicInitPhaseBlock CubicGridBitGate

def packedCandidates (J w k e : Nat) (ss : List CubicPeriodicComposite.FactorSeed)
    (ls : List CheckedCache) : List Nat :=
  offsets k (CubicPeriodicComposite.possiblePrimes J w ss &&&
    unmarked w (packedListMask 360 J w e ls))

theorem packedCandidate_mem (p m J w k e j : Nat)
    (ss : List CubicPeriodicComposite.FactorSeed) (ts : List CheckedCache)
    (hW : w≤2^k) (hj : j<w) (hm : m%360=e) (hp : NoFactors (qAt J j))
    (H : p^3+qAt J j=(qAt J j)^m+p) :
    j∈packedCandidates J w k e ss ts := by
  have b : (packedListMask 360 J w e ts).testBit j=false := by
    cases hb : (packedListMask 360 J w e ts).testBit j with
    | false => rfl
    | true => exact False.elim (packedListMask_sound 360 J w e p m j ts hm hb H)
  have h0 := CubicPeriodicComposite.possiblePrimes_keeps J w j ss hj hp
  apply (mem_offsets _ _ _).mpr
  refine ⟨Nat.lt_of_lt_of_le hj hW,?_⟩
  rw [Nat.testBit_and,h0,unmarked_get w _ j hj,b]
  rfl

#print axioms packedCandidate_mem
end CubicPackedCoarse

