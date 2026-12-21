import OMAReductions.R_oeis_a186188_R1

-- Reduction oeis-a186188.R1.H2.R1 of oeis-a186188.R1.H2.
-- Compresses the unbounded Kolakoski iteration conjecture (for all n > 3000) to dyadic endpoints:
-- H1: A156077(1) = 1, A156077 is monotone, and A156077(n) < n for all n >= 2;
-- H2: threshold characterization of A186188(n) via iterates of A156077 (for n >= 1, k >= 2);
-- H3: dyadic endpoint bounds 2 <= A156077^[k-1](2^k) and A156077^[k+1](2^(k+1)-1) = 1 for k >= 11.

namespace OMA.R_oeis_a186188_R1_H2_R1

open OMA.S_oeis_a186188 OMA.R_oeis_a186188_R1

private lemma iter_mono {g : ℕ → ℕ} (hmono : ∀ m n, m ≤ n → g m ≤ g n) :
    ∀ k m n, m ≤ n → g^[k] m ≤ g^[k] n := by
  intro k
  induction k with
  | zero => intro m n h; exact h
  | succ k ih =>
    intro m n h
    simp only [Function.iterate_succ_apply']
    exact hmono _ _ (ih m n h)

private lemma iter_ge_one {g : ℕ → ℕ} (h1 : g 1 = 1) (hmono : ∀ m n, m ≤ n → g m ≤ g n) :
    ∀ k n, 1 ≤ n → 1 ≤ g^[k] n := by
  intro k
  induction k with
  | zero => intro n hn; exact hn
  | succ k ih =>
    intro n hn
    simp only [Function.iterate_succ_apply']
    have hge := ih n hn
    have hle := hmono 1 (g^[k] n) hge
    rwa [h1] at hle

/-- Basic order properties of `A156077`: fixed at `1`, monotone, and strictly contractive on `n ≥ 2`. -/
def H1 : Prop :=
  A156077 1 = 1 ∧ (∀ m n : ℕ, m ≤ n → A156077 m ≤ A156077 n) ∧
    (∀ n : ℕ, 2 ≤ n → A156077 n < n)

/-- Threshold characterization of `A186188` in terms of iterates of `A156077`. -/
def H2 : Prop := ∀ n k : ℕ, 1 ≤ n → 2 ≤ k →
  (A186188 n ≤ k ↔ A156077^[k] n = 1) ∧ (k ≤ A186188 n ↔ 2 ≤ A156077^[k - 1] n)

/-- Dyadic endpoint condition for all `k ≥ 11`. -/
def H3 : Prop := ∀ k : ℕ, 11 ≤ k →
  2 ≤ A156077^[k - 1] (2 ^ k) ∧ A156077^[k + 1] (2 ^ (k + 1) - 1) = 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a186188_R1.H2 := by
  intro h1 h2 h3 n hn
  let k : ℕ := Nat.log 2 n
  have hk11 : 11 ≤ k := by
    apply Nat.le_log_of_pow_le (by decide)
    omega
  have hlo : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi : n ≤ 2 ^ (k + 1) - 1 := by
    have hlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    omega
  obtain ⟨hlow_end, hhi_end⟩ := h3 k hk11
  have hlow_n : 2 ≤ A156077^[k - 1] n :=
    le_trans hlow_end (iter_mono h1.2.1 (k - 1) (2 ^ k) n hlo)
  have hhi_le : A156077^[k + 1] n ≤ 1 := by
    have hm := iter_mono h1.2.1 (k + 1) n (2 ^ (k + 1) - 1) hhi
    omega
  have hhi_ge : 1 ≤ A156077^[k + 1] n := iter_ge_one h1.1 h1.2.1 (k + 1) n (by omega)
  have hhi_eq : A156077^[k + 1] n = 1 := by omega
  have hge_k : k ≤ A186188 n := (h2 n k (by omega) (by omega)).2.mpr hlow_n
  have hle_k1 : A186188 n ≤ k + 1 := (h2 n (k + 1) (by omega) (by omega)).1.mpr hhi_eq
  omega

end OMA.R_oeis_a186188_R1_H2_R1
