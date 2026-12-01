import FormalConjectures.Wikipedia.DiophantineTuple

/-!
Classical regular completion of a Diophantine triple.
This independent formalization does not prove uniqueness among arbitrary extensions.
The classification below assumes the regularity equation explicitly.
-/

namespace DiophantineTuple.RegularCompletion

theorem plus_square {R : Type*} [CommSemiring R] (a b c r s t : R)
    (hr : r ^ 2 = a * b + 1) (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    a * (a + b + c + 2 * a * b * c + 2 * r * s * t) + 1 =
      (a * t + r * s) ^ 2 := by
  calc
    _ = a ^ 2 * (b * c + 1) + (a * b + 1) * (a * c + 1) +
        2 * a * r * s * t := by ring
    _ = a ^ 2 * t ^ 2 + r ^ 2 * s ^ 2 + 2 * a * r * s * t := by
      rw [hr, hs, ht]
    _ = _ := by ring

theorem minus_square {R : Type*} [CommRing R] (a b c r s t : R)
    (hr : r ^ 2 = a * b + 1) (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    a * (a + b + c + 2 * a * b * c - 2 * r * s * t) + 1 =
      (a * t - r * s) ^ 2 := by
  calc
    _ = a ^ 2 * (b * c + 1) + (a * b + 1) * (a * c + 1) -
        2 * a * r * s * t := by ring
    _ = a ^ 2 * t ^ 2 + r ^ 2 * s ^ 2 - 2 * a * r * s * t := by
      rw [hr, hs, ht]
    _ = _ := by ring

/-- All integer solutions of the regularity equation, including the smaller branch. -/
theorem classification (a b c r s t d : ℤ)
    (hr : r ^ 2 = a * b + 1) (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    (a + b - c - d) ^ 2 = 4 * (a * b + 1) * (c * d + 1) ↔
      d = a + b + c + 2 * a * b * c + 2 * r * s * t ∨
      d = a + b + c + 2 * a * b * c - 2 * r * s * t := by
  have hfactor :
      (d - (a + b + c + 2 * a * b * c + 2 * r * s * t)) *
        (d - (a + b + c + 2 * a * b * c - 2 * r * s * t)) =
      (a + b - c - d) ^ 2 - 4 * (a * b + 1) * (c * d + 1) := by
    calc
      _ = (d - (a + b + c + 2 * a * b * c)) ^ 2 -
          4 * r ^ 2 * s ^ 2 * t ^ 2 := by ring
      _ = _ := by rw [hr, hs, ht]; ring
  rw [← sub_eq_zero, ← hfactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The two algebraic branches each have all three explicit square witnesses. -/
theorem branch_certificates (a b c r s t : ℤ)
    (hr : r ^ 2 = a * b + 1) (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    let dp := a + b + c + 2 * a * b * c + 2 * r * s * t
    let dm := a + b + c + 2 * a * b * c - 2 * r * s * t
    (a * dp + 1 = (a * t + r * s) ^ 2 ∧
     b * dp + 1 = (b * s + r * t) ^ 2 ∧
     c * dp + 1 = (c * r + s * t) ^ 2) ∧
    (a * dm + 1 = (a * t - r * s) ^ 2 ∧
     b * dm + 1 = (b * s - r * t) ^ 2 ∧
     c * dm + 1 = (c * r - s * t) ^ 2) := by
  dsimp
  have hr' : r ^ 2 = b * a + 1 := by simpa [mul_comm] using hr
  have hs' : s ^ 2 = c * a + 1 := by simpa [mul_comm] using hs
  have ht' : t ^ 2 = c * b + 1 := by simpa [mul_comm] using ht
  exact ⟨⟨plus_square a b c r s t hr hs ht,
    by convert plus_square b a c r t s hr' ht hs using 1 <;> ring,
    by convert plus_square c a b s t r hs' ht' hr using 1 <;> ring⟩,
    ⟨minus_square a b c r s t hr hs ht,
    by convert minus_square b a c r t s hr' ht hs using 1 <;> ring,
    by convert minus_square c a b s t r hs' ht' hr using 1 <;> ring⟩⟩

/-- Compatibility with the original natural-number definition, with exact cardinality. -/
theorem regularExtension_four_tuple (a b c : ℕ)
    (hcard : ({a, b, c} : Finset ℕ).card = 3)
    (htriple : IsIntegralDiophantineTuple {a, b, c}) :
    IsIntegralDiophantineTuple {a, b, c, regularExtension a b c} ∧
    ({a, b, c, regularExtension a b c} : Finset ℕ).card = 4 ∧
    max a (max b c) < regularExtension a b c := by
  have ha : a ≠ 0 := htriple.1 a (by simp)
  have hb : b ≠ 0 := htriple.1 b (by simp)
  have hc : c ≠ 0 := htriple.1 c (by simp)
  have hab : a ≠ b := by intro h; simp [h] at hcard
  have hac : a ≠ c := by intro h; simp [h] at hcard
  have hbc : b ≠ c := by intro h; simp [h] at hcard
  obtain ⟨r, hr⟩ := htriple.2 a (by simp) b (by simp) hab
  obtain ⟨s, hs⟩ := htriple.2 a (by simp) c (by simp) hac
  obtain ⟨t, ht⟩ := htriple.2 b (by simp) c (by simp) hbc
  have hr2 : r ^ 2 = a * b + 1 := by nlinarith [hr]
  have hs2 : s ^ 2 = a * c + 1 := by nlinarith [hs]
  have ht2 : t ^ 2 = b * c + 1 := by nlinarith [ht]
  have hroot : Nat.sqrt ((a * b + 1) * (a * c + 1) * (b * c + 1)) = r * s * t := by
    rw [← hr2, ← hs2, ← ht2, ← mul_pow, ← mul_pow, Nat.sqrt_eq']
  have hd : regularExtension a b c = a + b + c + 2 * a * b * c + 2 * r * s * t := by
    simp only [regularExtension, hroot]; ring
  have had : IsSquare (a * regularExtension a b c + 1) :=
    ⟨a * t + r * s, by rw [hd, plus_square a b c r s t hr2 hs2 ht2, pow_two]⟩
  have hbd : IsSquare (b * regularExtension a b c + 1) := by
    refine ⟨b * s + r * t, ?_⟩
    have h := plus_square b a c r t s (by simpa [mul_comm] using hr2) ht2 hs2
    rw [hd]
    convert h using 1 <;> ring
  have hcd : IsSquare (c * regularExtension a b c + 1) := by
    refine ⟨c * r + s * t, ?_⟩
    have h := plus_square c a b s t r (by simpa [mul_comm] using hs2)
      (by simpa [mul_comm] using ht2) hr2
    rw [hd]
    convert h using 1 <;> ring
  have hmax : max a (max b c) < regularExtension a b c := by
    rw [hd]; omega
  have hn : regularExtension a b c ∉ ({a, b, c} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have heq : ({a, b, c, regularExtension a b c} : Finset ℕ) =
      insert (regularExtension a b c) {a, b, c} := by ext x; simp; tauto
  refine ⟨?_, ?_, hmax⟩
  · rw [heq]
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · exact htriple.1 x hx
    · have hx : ∀ x ∈ ({a, b, c} : Finset ℕ), IsSquare (x * regularExtension a b c + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      intro x hx' y hy' hxy
      rcases Finset.mem_insert.mp hx' with rfl | hx'
      · rcases Finset.mem_insert.mp hy' with rfl | hy'
        · exact (hxy rfl).elim
        · simpa [mul_comm] using hx y hy'
      · rcases Finset.mem_insert.mp hy' with rfl | hy'
        · exact hx x hx'
        · exact htriple.2 x hx' y hy' hxy
  · rw [heq, Finset.card_insert_of_notMem hn, hcard]

end DiophantineTuple.RegularCompletion

-- Parent type is checked without using the open conjecture as a proof.
example : (type_of% @_root_.DiophantineTuple.hasUniqueExtension_of_forall) =
    _root_.DiophantineTuple.HasUniqueExtensionOfForall := rfl

example (a b c r s t d : ℤ)
    (hr : r ^ 2 = a * b + 1) (hs : s ^ 2 = a * c + 1)
    (ht : t ^ 2 = b * c + 1) :
    (a + b - c - d) ^ 2 = 4 * (a * b + 1) * (c * d + 1) ↔
      d = a + b + c + 2 * a * b * c + 2 * r * s * t ∨
      d = a + b + c + 2 * a * b * c - 2 * r * s * t :=
  _root_.DiophantineTuple.RegularCompletion.classification a b c r s t d hr hs ht

example : ∀ a b c : ℕ, ({a, b, c} : Finset ℕ).card = 3 →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple {a, b, c} →
    _root_.DiophantineTuple.IsIntegralDiophantineTuple
      {a, b, c, _root_.DiophantineTuple.regularExtension a b c} ∧
    ({a, b, c, _root_.DiophantineTuple.regularExtension a b c} : Finset ℕ).card = 4 ∧
    max a (max b c) < _root_.DiophantineTuple.regularExtension a b c :=
  _root_.DiophantineTuple.RegularCompletion.regularExtension_four_tuple
#print axioms DiophantineTuple.RegularCompletion.plus_square
#print axioms DiophantineTuple.RegularCompletion.minus_square
#print axioms DiophantineTuple.RegularCompletion.classification
#print axioms DiophantineTuple.RegularCompletion.branch_certificates
#print axioms DiophantineTuple.RegularCompletion.regularExtension_four_tuple
