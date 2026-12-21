import Mathlib.Algebra.Ring.GrindInstances
import Lean.Elab.Tactic.Grind

namespace Green21OrderedPullback
def row {F : Type*} [CommRing F] (f : Nat → Nat → Nat → Nat → F)
    (b c : F) (i j k l m : Nat) : F :=
  f i j k l + b * f j k l m + c * f i j l m

set_option maxHeartbeats 2000000 in
theorem ninePolynomialCertificate {F : Type*} [CommRing F]
    (f : Nat → Nat → Nat → Nat → F) (b c : F) :
    (1 + c)^2 * (1 + b + c) * f 0 1 2 3 =
        (c^2 + 2 * c + 1) * row f b c 0 1 2 3 4
      + (b * c + b + c^2 + c) * row f b c 0 1 2 3 5
      + (b * c + c^2) * row f b c 0 1 2 3 6
      + (b * c^2 + c^3) * row f b c 0 1 2 3 7
      + (-c^2 - c) * row f b c 0 1 3 4 5
      + (-c^2) * row f b c 0 1 3 4 6
      + (-c^3) * row f b c 0 1 3 4 7
      + (-b * c - c^2) * row f b c 0 1 3 5 6
      + (-b * c^2 - c^3) * row f b c 0 1 3 5 7
      + (-b * c^2 - c^3) * row f b c 0 1 3 6 7
      + (-b * c^3 - c^4) * row f b c 0 1 3 7 8
      + (c^2) * row f b c 0 1 4 5 6
      + (c^3) * row f b c 0 1 4 5 7
      + (c^3) * row f b c 0 1 4 6 7
      + (c^4) * row f b c 0 1 4 7 8
      + (b * c^2) * row f b c 0 1 5 6 7
      + (b * c^3) * row f b c 0 1 5 7 8
      + (-b^2 * c) * row f b c 0 2 3 4 6
      + (b^2 * c) * row f b c 0 2 3 4 7
      + (b^2 * c + b * c^2) * row f b c 0 2 3 5 6
      + (-b^2 * c - b * c^2) * row f b c 0 2 3 5 7
      + (-b * c^2) * row f b c 0 2 4 5 6
      + (b * c^2) * row f b c 0 2 4 5 7
      + (b^2 * c^2) * row f b c 0 2 4 6 7
      + (-b^2 * c^2) * row f b c 0 2 4 7 8
      + (-b^2 * c^2) * row f b c 0 2 5 6 7
      + (b^2 * c^2) * row f b c 0 2 5 7 8
      + (-b * c - b) * row f b c 1 2 3 4 5
      + (b^2 * c - b * c) * row f b c 1 2 3 4 6
      + (-b^2 * c - b * c^2) * row f b c 1 2 3 4 7
      + (-b^2 * c - b^2 - b * c^2 - b * c) * row f b c 1 2 3 5 6
      + (-b^2 * c - b * c^2) * row f b c 1 2 3 6 7
      + (-b^2 * c^2 - b * c^3) * row f b c 1 2 3 7 8
      + (b * c^2 + b * c) * row f b c 1 2 4 5 6
      + (-b^2 * c^2 + b * c^2) * row f b c 1 2 4 6 7
      + (b^2 * c^2 + b * c^3) * row f b c 1 2 4 7 8
      + (b^2 * c^2 + b^2 * c) * row f b c 1 2 5 6 7
      + (b * c) * row f b c 1 3 4 5 6
      + (b * c^2) * row f b c 1 3 4 5 7
      + (b * c^2) * row f b c 1 3 4 6 7
      + (b * c^3) * row f b c 1 3 4 7 8
      + (b^2 * c) * row f b c 1 3 5 6 7
      + (b^2 * c^2) * row f b c 1 3 5 7 8
      + (-b * c^2) * row f b c 1 4 5 6 7
      + (-b * c^3) * row f b c 1 4 5 7 8
      + (-b^2 * c^2) * row f b c 1 5 6 7 8
      + (b^2) * row f b c 2 3 4 5 6
      + (b^2 * c) * row f b c 2 3 4 5 7
      + (b^2 * c) * row f b c 2 3 4 6 7
      + (b^2 * c^2) * row f b c 2 3 4 7 8
      + (b^3) * row f b c 2 3 5 6 7
      + (b^3 * c) * row f b c 2 3 5 7 8
      + (-b^2 * c) * row f b c 2 4 5 6 7
      + (-b^2 * c^2) * row f b c 2 4 5 7 8
      + (-b^3 * c) * row f b c 2 5 6 7 8
      + (-b^3 - b^2 * c) * row f b c 3 4 5 6 7
      + (-b^3 * c - b^2 * c^2) * row f b c 3 4 5 7 8
      + (-b^4 - b^3 * c) * row f b c 3 5 6 7 8
      + (b^4 + 2 * b^3 * c + b^2 * c^2) * row f b c 4 5 6 7 8 := by
  unfold row
  grind

theorem firstFaceZero {F : Type*} [CommRing F] [NoZeroDivisors F]
    (f : Nat → Nat → Nat → Nat → F) (b c : F)
    (hc : 1 + c ≠ 0) (hs : 1 + b + c ≠ 0)
    (h : ∀ i j k l m : Nat, i < j → j < k → k < l → l < m → m < 9 →
      row f b c i j k l m = 0) :
    f 0 1 2 3 = 0 := by
  have hz : (1 + c)^2 * (1 + b + c) * f 0 1 2 3 = 0 := by
    rw [ninePolynomialCertificate]
    have w01234 := h 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01235 := h 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01236 := h 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01237 := h 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01345 := h 0 1 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01346 := h 0 1 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01347 := h 0 1 3 4 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01356 := h 0 1 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01357 := h 0 1 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01367 := h 0 1 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01378 := h 0 1 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01456 := h 0 1 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01457 := h 0 1 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01467 := h 0 1 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01478 := h 0 1 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01567 := h 0 1 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w01578 := h 0 1 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w02346 := h 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w02347 := h 0 2 3 4 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w02356 := h 0 2 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w02357 := h 0 2 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w02456 := h 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w02457 := h 0 2 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w02467 := h 0 2 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w02478 := h 0 2 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w02567 := h 0 2 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w02578 := h 0 2 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w12345 := h 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w12346 := h 1 2 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w12347 := h 1 2 3 4 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w12356 := h 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w12367 := h 1 2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w12378 := h 1 2 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w12456 := h 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w12467 := h 1 2 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w12478 := h 1 2 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w12567 := h 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w13456 := h 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w13457 := h 1 3 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w13467 := h 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w13478 := h 1 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w13567 := h 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w13578 := h 1 3 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w14567 := h 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w14578 := h 1 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w15678 := h 1 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w23456 := h 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w23457 := h 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w23467 := h 2 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w23478 := h 2 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w23567 := h 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w23578 := h 2 3 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w24567 := h 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w24578 := h 2 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w25678 := h 2 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w34567 := h 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w34578 := h 3 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w35678 := h 3 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have w45678 := h 4 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [w01234, w01235, w01236, w01237, w01345, w01346, w01347, w01356, w01357, w01367, w01378, w01456, w01457, w01467, w01478, w01567, w01578, w02346, w02347, w02356, w02357, w02456, w02457, w02467, w02478, w02567, w02578, w12345, w12346, w12347, w12356, w12367, w12378, w12456, w12467, w12478, w12567, w13456, w13457, w13467, w13478, w13567, w13578, w14567, w14578, w15678, w23456, w23457, w23467, w23478, w23567, w23578, w24567, w24578, w25678, w34567, w34578, w35678, w45678]
  have hc2 : (1 + c)^2 ≠ 0 := by
    rw [pow_two]
    intro hv
    rcases mul_eq_zero.mp hv with hv | hv <;> exact hc hv
  rcases mul_eq_zero.mp hz with hl | hf
  · rcases mul_eq_zero.mp hl with hcc | hss
    · exact (hc2 hcc).elim
    · exact (hs hss).elim
  · exact hf

end Green21OrderedPullback
#print axioms Green21OrderedPullback.ninePolynomialCertificate
#print axioms Green21OrderedPullback.firstFaceZero
