import OMAStatements.S_oeis_a183634

-- Credit: @science-prince (shorter proof, Apache-2.0)
-- OEIS A183634, R. H. Hardin. Formulas by Colin Barker, proof by Christian Krause.
-- https://oeis.org/A183634/a183634.txt
-- Left to Solve #18687 (ivillar), #33219 (Genbox), #223214 (1-13rm0d).
-- Modified the row-sum argument of https://github.com/lefttosolve2/open-math-agents/pull/223214
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.

namespace OMA.S_oeis_a183634

abbrev Row := Fin 2 → Fin 4
def R (r : Row) : Fin 7 := ⟨r 0 + (r 1 : ℕ), by omega⟩
def c (s : Fin 7) := Fintype.card {r // R r = s}

-- The next row sum is forced. Reversing the sum preserves its multiplicity.
def T (s : Fin 7) : ℕ → Fin 7
  | 0 => s
  | j + 1 => (T s j).rev

lemma count (n : ℕ) : a n = 2 + 2 ^ (2 + n) + 2 * 3 ^ (1 + n) + 4 ^ (1 + n) := by
  have step (u v) : BlockOK u v ↔ R v = (R u).rev := by
    rw [Fin.ext_iff, Fin.val_rev]
    simp only [BlockOK, R]; omega
  let f (x : {x : Fin (n+1) → Row // ∀ i : Fin n, BlockOK (x i.castSucc) (x i.succ)}) := R (x.1 0)
  rw [a, Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  -- A fiber with first sum s is a product of sets of admissible rows.
  trans ∑ s : Fin 7, c s ^ (n+1)
  · refine Finset.sum_congr rfl fun s _ => ?_
    have e : {x // f x = s} ≃ (∀ j : Fin (n+1), {r // R r = T s j}) :=
      { toFun := fun x j => ⟨x.1.1 j, by
          induction j using Fin.induction with
          | zero => exact x.2
          | succ i h => exact ((step _ _).mp (x.1.2 i)).trans (congrArg Fin.rev h)⟩
        invFun := fun y => ⟨⟨fun j => (y j).1, fun i => (step _ _).mpr
          ((y i.succ).2.trans (congrArg Fin.rev (y i.castSucc).2.symm))⟩, (y 0).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h (j : ℕ) : c (T s j) = c s := by
      induction j with
      | zero => rfl
      | succ j ih => exact ((show ∀ i : Fin 7, c i.rev = c i by decide) _).trans ih
    rw [Nat.card_congr e, Nat.card_pi]
    simp only [Nat.card_eq_fintype_card]
    change (∏ j : Fin (n+1), c (T s j)) = _
    simp [h]
  · have table : ∀ i : Fin 7, c i = min (i.val+1) (7-i.val) := by decide
    simp [table, Fin.sum_univ_succ]; ring

end OMA.S_oeis_a183634

open OMA.S_oeis_a183634 PowerSeries

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183634.main := by
  refine ⟨fun n hn => ?_, ?_, fun n _ => count n⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n-5, by omega⟩
    change (a (m+5) : ℤ) = 10*a (m+4) - 35*a (m+3) + 50*a (m+2) - 24*a (m+1)
    simp only [count]
    push_cast; ring
  -- Clear the unit denominator and compare coefficients. Degrees 0 through 4
  -- give the numerator. Higher coefficients vanish by the closed formula.
  · unfold G
    rw [eq_mul_inv_iff_mul_eq (by simp)]
    simp only [← map_ofNat (C : ℚ →+* ℚ⟦X⟧), pow_succ, pow_zero, one_mul, ← mul_assoc,
      mul_sub, mul_add, sub_mul, mul_one]
    ext n
    rcases n with _ | _ | _ | _ | _ | m <;>
      simp [coeff_mul_C, coeff_succ_mul_X, coeff_C, count] <;> ring
