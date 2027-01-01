import AugmentedCover
namespace CubicSavedPrimeScreen
open CubicInitPhaseBlock CubicPhaseTile CubicFactorBands CubicGridBitGate
open CubicPackedPower CubicBalancedCover CubicSyntheticPeriods CubicSevenFinePhases

structure Screen (J w : Nat) where
  bits : Nat
  keeps : ∀ j, j<w → NoFactors (qAt J j) → bits.testBit j=true

def fromFactorBands (J w : Nat) (gs : List FactorBand) (word : Nat)
    (eqn : word=unmarked w (blocks J w gs)) : Screen J w := by
  refine ⟨word,?_⟩
  intro j hj hp
  have z : (blocks J w gs).testBit j=false := by
    cases b : (blocks J w gs).testBit j with
    | false => rfl
    | true => exact False.elim ((blocks_sound _ _ _ _ b) hp)
  simp only [eqn,unmarked_get w _ j hj,z,Bool.not_false]

def concatChunks (w : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun chunk acc=>chunk ||| (acc <<< w)) 0

def screened (J w D e : Nat) (s : Screen J w) (ts : List CheckedCache) (more : List Nat) : Nat :=
  (s.bits &&& unmarked w (packedListMask D J w e ts)) &&&
      unmarked w (blockSyntheticMask D J w e more)

theorem screened_keeps (p m J w D e i : Nat) (s : Screen J w)
    (ts : List CheckedCache) (more : List Nat) (hi : i<w) (hm : m%D=e) (hp : NoFactors (qAt J i))
    (H : p^3+qAt J i=(qAt J i)^m+p) : (screened J w D e s ts more).testBit i=true := by
  have a := s.keeps i hi hp
  have b : (packedListMask D J w e ts).testBit i=false := by
    cases z : (packedListMask D J w e ts).testBit i with
    | false => rfl
    | true => exact False.elim (packedListMask_sound D J w e p m i ts hm z H)
  have c : (blockSyntheticMask D J w e more).testBit i=false := by
    cases z : (blockSyntheticMask D J w e more).testBit i with
    | false => rfl
    | true => exact False.elim (synthetic_mask_sound D J w e p m i more hm z H)
  simp only [screened,Nat.testBit_and,a,unmarked_get w _ i hi,b,c,Bool.not_false,Bool.and_self]

theorem screened_closed (p m J w e i : Nat) (s : Screen J w)
    (ts : List CheckedCache) (more : List Nat) (keys : ShiftKeys) (bs : List (CheckedCoarse J e))
    (hi : i<w) (hm : m%360=e) (hp : NoFactors (qAt J i))
    (ka : keys.positions=bs.flatMap CheckedCoarse.keys)
    (cov : covered (screened J w 360 e s ts more) w keys=true) :
    p^3+qAt J i≠(qAt J i)^m+p := by
  intro H
  have z := covered_mem _ _ _ _ hi (screened_keeps p m J w 360 e i s ts more hi hm hp H) cov
  rw [ka] at z
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp z
  exact b.closed i p m mem hm hp H

theorem littlePacked : concatChunks 4 [0x1,0x2,0x3]=0x321 := by decide +kernel

#print axioms fromFactorBands
#print axioms screened_keeps
#print axioms screened_closed
#print axioms littlePacked
end CubicSavedPrimeScreen
