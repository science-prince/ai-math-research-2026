import CoarsePacked

namespace CubicBalancedCover
open CubicInitSharedPhase CubicInitPhaseRows CubicInitPhaseBlock CubicGridBitGate CubicPackedPower

inductive ShiftKeys where
  | leaf (keys : List Nat)
  | join (delta : Nat) (left right : ShiftKeys)

def ShiftKeys.positions : ShiftKeys → List Nat
  | .leaf ks => ks
  | .join d l r => l.positions ++ r.positions.map (d+·)

def ShiftKeys.word : ShiftKeys → Nat
  | .leaf ks => bitsOf id ks
  | .join d l r => l.word ||| (r.word <<< d)

theorem word_bit (x : ShiftKeys) (j : Nat) :
    x.word.testBit j=true ↔ j∈x.positions := by
  induction x generalizing j with
  | leaf ks =>
    rw [ShiftKeys.word,ShiftKeys.positions,bits_spec]
    constructor
    · rintro ⟨k,h,e⟩
      exact e ▸ h
    · intro h
      exact ⟨j,h,rfl⟩
  | join d l r hl hr =>
    change ((l.word ||| (r.word <<< d)).testBit j=true) ↔
      j∈l.positions++r.positions.map (d+·)
    rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_shiftLeft,
      Bool.and_eq_true_iff,hl,hr,List.mem_append]
    constructor
    · rintro (h|⟨h₀,h₁⟩)
      · exact Or.inl h
      · exact Or.inr (List.mem_map.mpr ⟨j-d,h₁,by have hle := of_decide_eq_true h₀; omega⟩)
    · rintro (h|h)
      · exact Or.inl h
      · obtain ⟨k,mk,eq⟩ := List.mem_map.mp h
        change d+k=j at eq
        have z : j-d=k := by omega
        exact Or.inr ⟨decide_eq_true (show d≤j by omega),z.symm ▸ mk⟩

def covered (live : Nat) (w : Nat) (keys : ShiftKeys) : Bool :=
  (live &&& unmarked w keys.word)==0

theorem covered_mem (live w i : Nat) (keys : ShiftKeys) (hi : i<w)
    (hs : live.testBit i=true) (ok : covered live w keys=true) :
    i∈keys.positions := by
  have h := congrArg (fun a : Nat => a.testBit i) (beq_iff_eq.mp ok)
  change (live &&& unmarked w keys.word).testBit i=(0:Nat).testBit i at h
  rw [show (0:Nat).testBit i=false by simp] at h
  rw [Nat.testBit_and,hs,Bool.true_and,unmarked_get w _ i hi] at h
  apply (word_bit _ _).mp
  cases z : keys.word.testBit i <;> simp_all

def packedLive (J w D e : Nat) (ss : List CubicPeriodicComposite.FactorSeed)
    (ts : List CheckedCache) : Nat :=
  CubicPeriodicComposite.possiblePrimes J w ss &&&
    unmarked w (packedListMask D J w e ts)

theorem survivor (p m J w D e i : Nat) (ss : List CubicPeriodicComposite.FactorSeed)
    (ts : List CheckedCache) (hi : i<w) (hm : m%D=e) (hp : NoFactors (qAt J i))
    (H : p^3+qAt J i=(qAt J i)^m+p) :
    (packedLive J w D e ss ts).testBit i=true := by
  have b : (packedListMask D J w e ts).testBit i=false := by
    cases z : (packedListMask D J w e ts).testBit i with
    | false => rfl
    | true => exact False.elim (packedListMask_sound D J w e p m i ts hm z H)
  have z := CubicPeriodicComposite.possiblePrimes_keeps J w i ss hi hp
  simp only [packedLive,Nat.testBit_and,z,unmarked_get w _ i hi,b,Bool.not_false,Bool.and_self]

theorem closed (p m J w e i : Nat) (ss : List CubicPeriodicComposite.FactorSeed)
    (ts : List CheckedCache) (keys : ShiftKeys) (bs : List (CubicSevenFinePhases.CheckedCoarse J e))
    (hi : i<w) (hm : m%360=e) (hp : NoFactors (qAt J i))
    (ka : keys.positions=bs.flatMap CubicSevenFinePhases.CheckedCoarse.keys)
    (cov : covered (packedLive J w 360 e ss ts) w keys=true) :
    p^3+qAt J i≠(qAt J i)^m+p := by
  intro H
  have z := covered_mem _ _ _ _ hi (survivor p m J w 360 e i ss ts hi hm hp H) cov
  rw [ka] at z
  obtain ⟨b,_,mem⟩ := List.mem_flatMap.mp z
  exact b.closed i p m mem hm hp H

theorem positive : covered 0x98 12 (.join 4 (.leaf [3]) (.leaf [0,3]))=true :=
  by decide +kernel

theorem missing : covered 0x98 12 (.join 4 (.leaf [3]) (.leaf [0,2]))=false :=
  by decide +kernel

#print axioms word_bit
#print axioms covered_mem
#print axioms survivor
#print axioms closed
#print axioms positive
#print axioms missing
end CubicBalancedCover
