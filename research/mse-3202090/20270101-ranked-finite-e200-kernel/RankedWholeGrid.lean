import RankedWitnessByte
import LiveSparseKeys
import AugmentedCover

namespace CubicRankedWholeGrid
open CubicCompactTail CubicInitPhaseBlock CubicSevenFinePhases CubicRankedWitnessByte

structure Packet where
  count : Nat
  words : Nat
  tape : Nat

/-- Consume exactly the candidate list, one independently checked packet at a time. -/
def checkPackets (J e : Nat) (marks : Array CheckedMark) (d : Dictionary) : List Packet → List Nat → Bool
  | [], ks => ks.isEmpty
  | u :: us, ks =>
      check J e marks d (ks.take u.count) u.words u.tape &&
        checkPackets J e marks d us (ks.drop u.count)

theorem packets_sound (J e : Nat) (marks : Array CheckedMark) (d : Dictionary) (packs : List Packet)
    (ks : List Nat) (ok : checkPackets J e marks d packs ks = true) (i p m : Nat)
    (mi : i ∈ ks) (hm : m % 360 = e) (hp : NoFactors (qAt J i)) :
    p ^ 3 + qAt J i ≠ (qAt J i) ^ m + p := by
  induction packs generalizing ks with
  | nil =>
    have z : ks.isEmpty = true := ok
    rw [List.isEmpty_iff] at z
    subst ks
    exact False.elim (List.not_mem_nil mi)
  | cons u us ih =>
    have a := Bool.and_eq_true_iff.mp ok
    have k : i ∈ ks.take u.count ++ ks.drop u.count := by
      rwa [List.take_append_drop]
    rcases List.mem_append.mp k with a0 | a1
    · have h := a.1
      unfold check at h
      cases v : decode d (ks.take u.count).length ⟨u.words,u.tape⟩ with
      | none => simp only [v, Bool.false_eq_true] at h
      | some vs =>
        have c : checked360 J e marks (ks.take u.count) vs = true := by simpa only [v] using h
        obtain ⟨z, hz⟩ := checked360_mem J e i marks (ks.take u.count) vs a0 c
        exact coarseEntry_sound J e i p m marks z hm hp hz
    · exact ih (ks.drop u.count) a.2 a1

theorem closes_live_window (J w e depth : Nat) (marks : Array CheckedMark) (d : Dictionary) (packs : List Packet)
    (gs : List CubicFactorBands.FactorBand) (ts : List CubicPackedPower.CheckedCache)
    (more : List Nat) (hw : w ≤ 2 ^ depth)
    (ok : checkPackets J e marks d packs
      (CubicFiniteSparseKeys.positions depth (CubicAugmentedCover.augmented J w 360 e gs ts more)) = true)
    (i p m : Nat) (hi : i < w) (hm : m % 360 = e) (hp : NoFactors (qAt J i)) :
    p ^ 3 + qAt J i ≠ (qAt J i) ^ m + p := by
  intro H
  have h := CubicAugmentedCover.retained p m J w 360 e i gs ts more hi hm hp H
  have mem := (CubicFiniteSparseKeys.mem_positions depth _ i).mpr ⟨Nat.lt_of_lt_of_le hi hw, h⟩
  exact packets_sound J e marks d packs _ ok i p m mem hm hp H

#print axioms packets_sound
#print axioms closes_live_window
end CubicRankedWholeGrid
