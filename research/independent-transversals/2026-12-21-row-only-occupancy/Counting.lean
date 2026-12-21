import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

noncomputable section
open Classical

namespace R72SignedEnergy

variable {J T : Type*} [Fintype J]

/-- An occupied fragment pins one Boolean shore; an unused one pins neither. -/
def Fits (p : J → Option Bool) (s : J → Bool) : Prop :=
  ∀ j b, p j = some b → s j = b

def freeCount (p : J → Option Bool) : ℕ := by
  exact (Finset.univ.filter (fun j => p j = none)).card

/-- The (2^u) compatible orientations of a prescribed partial shoreline. -/
theorem compatible_card (p : J → Option Bool) :
    Fintype.card {s : J → Bool // Fits p s} = 2 ^ freeCount p := by
  let A (j : J) := {b : Bool // ∀ a, p j = some a → b = a}
  let e : {s : J → Bool // Fits p s} ≃ ((j : J) → A j) :=
    { toFun := fun s j => ⟨s.val j, s.property j⟩
      invFun := fun s => ⟨(fun j => (s j).val), (fun j => (s j).property)⟩
      left_inv := fun s => by apply Subtype.ext; rfl
      right_inv := fun s => by funext j; apply Subtype.ext; rfl }
  have hA (j : J) : Fintype.card (A j) = if p j = none then 2 else 1 := by
    by_cases hj : p j = none
    · rw [if_pos hj]
      have ee : A j ≃ Bool :=
        { toFun := Subtype.val
          invFun := fun b => ⟨b, by simp [hj]⟩
          left_inv := fun x => by apply Subtype.ext; rfl
          right_inv := fun _ => rfl }
      exact (Fintype.card_congr ee).trans Fintype.card_bool
    · rw [if_neg hj]
      obtain ⟨b, hb⟩ : ∃ b, p j = some b := by
        cases h : p j with
        | none => exact (hj h).elim
        | some b => exact ⟨b, rfl⟩
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨b, ?_⟩, ?_⟩
      · intro a ha
        exact Option.some.inj (hb.symm.trans ha)
      · intro x
        apply Subtype.ext
        exact x.property b hb
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp only [hA, Finset.prod_ite, Finset.prod_const, one_pow, mul_one, freeCount]

theorem compatible_indicator (p : J → Option Bool) :
    (∑ s : J → Bool, if Fits p s then (1 : ℕ) else 0) = 2 ^ freeCount p := by
  rw [← Finset.card_filter, ← Fintype.card_subtype]
  exact compatible_card p

/-- The multiplicity identity supporting exponential occupancy-weighted counting.
Only shore-clean transversals are to be in `U`. For an independent transversal
which uses both shores of an incomplete fragment, no `p` should be assigned. -/
theorem occupancy_double_count (U : Finset T) (p : T → J → Option Bool) :
    (∑ s : J → Bool, ∑ a ∈ U,
      if Fits (p a) s then 2 ^ (Fintype.card J - freeCount (p a)) else 0) =
      2 ^ Fintype.card J * U.card := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ a ∈ U, 2 ^ Fintype.card J := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul,
        Finset.card_filter]
      rw [compatible_indicator, Nat.mul_comm]
      exact Nat.pow_sub_mul_pow _ (Finset.card_le_univ _)
    _ = _ := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

theorem two_add_le_twice_pow (k : ℕ) : 2 + k ≤ 2 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- The affine line through powers with exponents q-1 and q lies
below all powers on the integer lattice. -/
theorem occupancy_power_tangent (q r : ℕ) :
    2 ^ q * (2 + r) ≤ 2 * 2 ^ r + 2 ^ q * q := by
  by_cases hqr : q ≤ r
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hqr
    rw [Nat.pow_add]
    calc
      _ ≤ 2 ^ q * (2 * 2 ^ k + q) := Nat.mul_le_mul_left _ (by
        have h := two_add_le_twice_pow k
        omega)
      _ = _ := by rw [Nat.mul_add]; ac_rfl
  · by_cases h : r + 1 = q
    · rw [← h, Nat.pow_succ, Nat.mul_add, Nat.mul_add]
      omega
    · have h' : 2 + r ≤ q := by omega
      exact (Nat.mul_le_mul_left _ h').trans (Nat.le_add_left _ _)

private theorem sum_mul_left {X : Type*} (U : Finset X) (f : X → ℕ) (k : ℕ) :
    (∑ a ∈ U, k * f a) = k * (∑ a ∈ U, f a) := by
  simpa only [Nat.nsmul_eq_mul] using Finset.sum_nsmul U k f

/-- Exact discrete Jensen-style consequence with no real-analysis dependency.
If the average occupancy is at least q, then its averaged weight is at least 2^q. -/
theorem average_occupancy_weight {X : Type*} (U : Finset X) (r : X → ℕ)
    (q : ℕ) (hq : U.card * q ≤ ∑ a ∈ U, r a) :
    U.card * 2 ^ q ≤ ∑ a ∈ U, 2 ^ r a := by
  have h0 := Finset.sum_le_sum (s := U) (fun a _ => occupancy_power_tangent q (r a))
  rw [sum_mul_left, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_mul_left,
    Finset.sum_const, Finset.sum_const] at h0
  have h1 : 2 ^ q * (U.card • (2 : ℕ) + U.card * q) ≤
      2 ^ q * (U.card • (2 : ℕ) + ∑ a ∈ U, r a) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left hq _)
  have h2 := h1.trans h0
  rw [Nat.mul_add, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at h2
  have hex : 2 ^ q * (U.card * 2) = 2 * (U.card * 2 ^ q) := by ac_rfl
  have heq : 2 ^ q * (U.card * q) = U.card * (2 ^ q * q) := by ac_rfl
  rw [hex, heq] at h2
  omega

/-- Put the finite identities together. Every orientation in a chosen class
is given a uniform lower bound on its compatible-count and on mean occupancy.
No independence, measure, or concentration hypothesis is hidden in this lemma. -/
theorem from_good_cuts (U : Finset T) (p : T → J → Option Bool)
    (C : Finset (J → Bool)) (a q : ℕ)
    (hcount : ∀ s ∈ C, a ≤ (U.filter (fun t => Fits (p t) s)).card)
    (hmean : ∀ s ∈ C,
      (U.filter (fun t => Fits (p t) s)).card * q ≤
        ∑ t ∈ U.filter (fun t => Fits (p t) s), (Fintype.card J - freeCount (p t))) :
    C.card * a * 2 ^ q ≤ 2 ^ Fintype.card J * U.card := by
  rw [← occupancy_double_count U p]
  calc
    _ = ∑ _s ∈ C, a * 2 ^ q := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_assoc]
    _ ≤ ∑ s ∈ C, ∑ t ∈ U, if Fits (p t) s then
          2 ^ (Fintype.card J - freeCount (p t)) else 0 := by
      apply Finset.sum_le_sum
      intro s hs
      rw [← Finset.sum_filter]
      exact (Nat.mul_le_mul_right _ (hcount s hs)).trans
        (average_occupancy_weight _ _ _ (hmean s hs))
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end R72SignedEnergy

#print axioms R72SignedEnergy.compatible_card
#print axioms R72SignedEnergy.occupancy_double_count
#print axioms R72SignedEnergy.average_occupancy_weight
#print axioms R72SignedEnergy.from_good_cuts
