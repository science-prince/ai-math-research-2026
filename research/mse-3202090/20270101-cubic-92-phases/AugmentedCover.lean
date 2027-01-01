import FactorBands

namespace CubicAugmentedCover
open CubicBalancedCover CubicFactorBands CubicGridBitGate CubicSyntheticPeriods
open CubicSevenFinePhases CubicPackedPower CubicInitPhaseBlock

def augmented (J w D e : Nat) (gs : List FactorBand) (ts : List CheckedCache) (more : List Nat) : Nat :=
  groupedLive J w D e gs ts &&& unmarked w (blockSyntheticMask D J w e more)

theorem retained (p m J w D e i : Nat) (gs : List FactorBand) (ts : List CheckedCache) (more : List Nat)
    (hi : i<w) (hm : m%D=e) (hp : NoFactors (qAt J i))
    (H : p^3+qAt J i=(qAt J i)^m+p) :
    (augmented J w D e gs ts more).testBit i=true := by
  have main := grouped_keeps p m J w D e i gs ts hi hm hp H
  have b : (blockSyntheticMask D J w e more).testBit i=false := by
    cases z : (blockSyntheticMask D J w e more).testBit i with
    | false => rfl
    | true => exact False.elim (synthetic_mask_sound D J w e p m i more hm z H)
  simp only [augmented,Nat.testBit_and,main,unmarked_get w _ i hi,b,Bool.not_false,Bool.and_self]

theorem covered360 (p m J w e i : Nat) (gs : List FactorBand) (ts : List CheckedCache) (more : List Nat)
    (keys : ShiftKeys) (bs : List (CheckedCoarse J e))
    (hi : i<w) (hm : m%360=e) (hp : NoFactors (qAt J i))
    (ka : keys.positions=bs.flatMap CheckedCoarse.keys)
    (cov : covered (augmented J w 360 e gs ts more) w keys=true) :
    p^3+qAt J i≠(qAt J i)^m+p := by
  intro H
  have z := covered_mem _ _ _ _ hi (retained p m J w 360 e i gs ts more hi hm hp H) cov
  rw [ka] at z
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp z
  exact b.closed i p m mem hm hp H
#print axioms retained
#print axioms covered360
end CubicAugmentedCover
