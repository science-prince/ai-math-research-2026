import OMAReductions.R_oeis_a108068_R1_H2_R2

-- Reduction oeis-a108068.R1.H2.R2.H2.R2 of oeis-a108068.R1.H2.R2.H2.
-- Decomposes the interior-quadruple binomial test into:
--   H1: the converse of binomial_step (a passing binomial test forces equal factorial products).
--   H2: the pure Diophantine core (no 4-way strictly nested interior factorial-product collision).

namespace OMA.R_oeis_a108068_R1_H2_R2_H2_R2

def H1 : Prop :=
  ∀ a b c d : ℕ, 0 < a → a < c → c ≤ d → d < b → b - d < c - a →
    b.choose (b - d) = (b - d + 1).ascFactorial (c - a - (b - d)) * c.choose (c - a) →
    a.factorial * b.factorial = c.factorial * d.factorial

def H2 : Prop :=
  ∀ A B : Fin 4 → ℕ, StrictMono A → StrictAnti B → 2 ≤ A 0 →
    (∀ i, A i ≤ B i) →
    (∀ i j, (A i).factorial * (B i).factorial = (A j).factorial * (B j).factorial) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a108068_R1_H2_R2.H2 := by
  intro h1 h2 A B hA hB h0 hAB links _curves
  by_contra h
  push Not at h
  have hadj : ∀ t : Fin 3,
      (A t.castSucc).factorial * (B t.castSucc).factorial =
        (A t.succ).factorial * (B t.succ).factorial := by
    intro t
    have hlt : t.castSucc < t.succ := by simp
    have hlink := links t.castSucc t.succ hlt
    dsimp only at hlink
    have ha_pos : 0 < A t.castSucc :=
      lt_of_lt_of_le (by decide : 0 < 2) (h0.trans (hA.monotone (Fin.zero_le t.castSucc)))
    exact h1 (A t.castSucc) (B t.castSucc) (A t.succ) (B t.succ)
      ha_pos (hA hlt) (hAB t.succ) (hB hlt) (by omega) (not_ne_iff.mp (h t))
  have hconst : ∀ i : Fin 4,
      (A i).factorial * (B i).factorial = (A 0).factorial * (B 0).factorial := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ t ih => exact (hadj t).symm.trans ih
  exact h2 A B hA hB h0 hAB (fun i j => (hconst i).trans (hconst j).symm)

end OMA.R_oeis_a108068_R1_H2_R2_H2_R2
