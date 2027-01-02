import CompactTail

namespace CubicCanonicalCubicMarks
open CubicInitCachedImage CubicForbiddenGroupBit CubicCompactTail

/-- Exact bitmap of the image of the cubic x^3-x on a given list of residues. -/
def imageWord (l : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => 2 ^ subtractMod (a ^ 3) a l ||| imageWord l as

theorem image_of_member (l a : Nat) (as : List Nat) (ha : a ∈ as) :
    (imageWord l as).testBit (subtractMod (a ^ 3) a l) = true := by
  induction as with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b bs ih =>
    rw [imageWord, Nat.testBit_or]
    rcases List.mem_cons.mp ha with h | h
    · subst b
      rw [Nat.testBit_two_pow_self]
      rfl
    · rw [ih h]
      simp

def canonicalWord (l : Nat) : Nat :=
  (2^l - 1) ^^^ imageWord l (List.range l)

theorem readyCanonical (l : Nat) (hl : 1 < l) :
    readyCompact l (.bits (canonicalWord l)) = true := by
  unfold readyCompact
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true hl, List.all_eq_true.mpr ?_⟩
  intro a ha
  change Bool.not ((canonicalWord l).testBit (subtractMod (a^3) a l)) = true
  have hpos : 0 < l := Nat.lt_trans (by decide : 0 < 1) hl
  have hb : subtractMod (a ^ 3) a l < l := by
    unfold subtractMod
    exact Nat.mod_lt _ hpos
  rw [canonicalWord, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hb, image_of_member l a (List.range l) ha]
  rfl

def checked (l : Nat) (hl : 1 < l) : CheckedMark :=
  ⟨l, .bits (canonicalWord l), readyCanonical l hl⟩

theorem readyLiteral (l bits : Nat) (hl : 1 < l) (hbits : bits = canonicalWord l) :
    readyCompact l (.bits bits) = true := hbits.symm ▸ readyCanonical l hl

example : ((checked 7 (by decide)).marks.test 2) = true := by decide +kernel
example : ((checked 7 (by decide)).marks.test 0) = false := by decide +kernel

#print axioms image_of_member
#print axioms readyCanonical
#print axioms readyLiteral
end CubicCanonicalCubicMarks
