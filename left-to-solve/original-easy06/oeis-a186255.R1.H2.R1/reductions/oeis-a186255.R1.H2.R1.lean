import OMAReductions.R_oeis_a186255_R1
import Mathlib

/-!
# Structural Reduction of `oeis-a186255.R1.H2`

We establish the unconditional algebraic invariants and primality criterion for the
Cloitre–Hasler sequence `u` (OEIS A261303 / A186255):
1. No-underflow step formula: for `k ≥ 1` and `0 < u k`, `u (k + 1) = u k - gcd(u k, 3k + 2)`.
2. Zero restart formula: for `n ≥ 1`, `u n = 0 → u (n + 1) = 3 * n + 2`.
3. Upper bound: for `n ≥ 1`, `u n ≤ 3 * n - 1`.
4. Exact parity invariant: for all `n ≥ 3`, `(u n + n) % 2 = 1`.
   Consequently, every zero `n ≥ 3` is odd, satisfies `0 < u (n - 1)`, `u (n - 1)` odd,
   `u (n - 1) ∣ 3 * n - 1`, and `2 * u (n - 1) ≤ 3 * n - 1`.
5. Descent primality criterion: along any terminal `gcd = 1` descent from `j` to a zero `n`,
   `u k = n - k` for `j ≤ k ≤ n`, and no `1 < d ≤ n - j` divides `3 * n + 2`. Hence
   `3 * n + 2 < (n - j + 1) ^ 2` unconditionally forces `(3 * n + 2).Prime`.
6. Unconditional elimination of all jump-free runs (`u (j - 1) = 0`): for any such run
   ending at `n > 2`, `n = 4 * j - 1`, `3 * n + 2 = 12 * j - 1 < (3 * j) ^ 2`, so
   `(3 * n + 2).Prime` holds with no further hypothesis.

This reduces `oeis-a186255.R1.H2` to two clean structural hypotheses:
- `H1`: direct jump-to-zero arrivals (`u (n - 1) ≥ 2`, odd proper divisor of `3 * n - 1`).
- `H2`: terminal descent length bound after a nontrivial gcd jump (`3 * n + 2 < (n - j + 1) ^ 2`).
-/

namespace A186255Descent

open OMA.S_oeis_a186255

theorem u_step {k : ℕ} (hk : 1 ≤ k) :
    u (k + 1) = Int.natAbs ((u k : ℤ) - (Nat.gcd (u k) (3 * (k + 1) - 1) : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

theorem u_succ_of_zero {k : ℕ} (hk : 1 ≤ k) (hz : u k = 0) :
    u (k + 1) = 3 * k + 2 := by
  rw [u_step hk, hz]
  simp only [Nat.gcd_zero_left, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
  omega

theorem u_succ_of_pos {k : ℕ} (hk : 1 ≤ k) (hpos : 0 < u k) :
    u (k + 1) = u k - Nat.gcd (u k) (3 * (k + 1) - 1) := by
  have hle : Nat.gcd (u k) (3 * (k + 1) - 1) ≤ u k := Nat.gcd_le_left _ hpos
  rw [u_step hk]
  omega

theorem u_le_linear : ∀ n : ℕ, 1 ≤ n → u n ≤ 3 * n - 1
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := u_le_linear (n + 1) (by omega)
    by_cases hz : u (n + 1) = 0
    · rw [u_succ_of_zero (by omega) hz]
      omega
    · have hpos : 0 < u (n + 1) := Nat.pos_of_ne_zero hz
      rw [u_succ_of_pos (by omega) hpos]
      omega

theorem u_two : u 2 = 0 := by decide

theorem u_add_n_odd : ∀ n : ℕ, 3 ≤ n → (u n + n) % 2 = 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | n + 4, _ => by
    have ih := u_add_n_odd (n + 3) (by omega)
    by_cases hz : u (n + 3) = 0
    · rw [u_succ_of_zero (by omega) hz]
      omega
    · have hpos : 0 < u (n + 3) := Nat.pos_of_ne_zero hz
      rw [u_succ_of_pos (by omega) hpos]
      have hgcd_le : Nat.gcd (u (n + 3)) (3 * (n + 4) - 1) ≤ u (n + 3) :=
        Nat.gcd_le_left _ hpos
      have hgcd_odd : Nat.gcd (u (n + 3)) (3 * (n + 4) - 1) % 2 = 1 := by
        by_contra heven
        have h2dvd : 2 ∣ Nat.gcd (u (n + 3)) (3 * (n + 4) - 1) := by omega
        have h2u : 2 ∣ u (n + 3) := h2dvd.trans (Nat.gcd_dvd_left _ _)
        have h2m : 2 ∣ (3 * (n + 4) - 1) := h2dvd.trans (Nat.gcd_dvd_right _ _)
        omega
      omega

theorem zero_pred_props {n : ℕ} (hn : 4 ≤ n) (hz : u n = 0) :
    0 < u (n - 1) ∧ u (n - 1) % 2 = 1 ∧ u (n - 1) ∣ 3 * n - 1 ∧
      2 * u (n - 1) ≤ 3 * n - 1 := by
  have hodd_n : (u n + n) % 2 = 1 := u_add_n_odd n (by omega)
  have hodd_p : (u (n - 1) + (n - 1)) % 2 = 1 := u_add_n_odd (n - 1) (by omega)
  have hu_odd : u (n - 1) % 2 = 1 := by omega
  have hu_pos : 0 < u (n - 1) := by omega
  have hstep : u n = u (n - 1) - Nat.gcd (u (n - 1)) (3 * n - 1) := by
    have hs := u_succ_of_pos (k := n - 1) (by omega) hu_pos
    have hkn : n - 1 + 1 = n := by omega
    rw [hkn] at hs
    exact hs
  have hgcd_le : Nat.gcd (u (n - 1)) (3 * n - 1) ≤ u (n - 1) := Nat.gcd_le_left _ hu_pos
  have hgcd_eq : Nat.gcd (u (n - 1)) (3 * n - 1) = u (n - 1) := by omega
  have hdvd : u (n - 1) ∣ 3 * n - 1 := by
    rw [← hgcd_eq]
    exact Nat.gcd_dvd_right _ _
  have hlin : u (n - 1) ≤ 3 * (n - 1) - 1 := u_le_linear (n - 1) (by omega)
  have hlt : u (n - 1) < 3 * n - 1 := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hq_ge : 2 ≤ q := by
    by_contra hqlt
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have h2le : 2 * u (n - 1) ≤ 3 * n - 1 := by
    rw [hq]
    nlinarith
  exact ⟨hu_pos, hu_odd, hdvd, h2le⟩

theorem descent_eq {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (hz : u n = 0)
    (hdesc : ∀ k : ℕ, j ≤ k → k < n → 0 < u k ∧ Nat.gcd (u k) (3 * (k + 1) - 1) = 1) :
    ∀ k : ℕ, j ≤ k → k ≤ n → u k = n - k := by
  intro k hjk hkn
  obtain ⟨d, rfl⟩ : ∃ d, k = n - d := ⟨n - k, by omega⟩
  induction d with
  | zero =>
    simpa using hz
  | succ d ih =>
    have hnd_ge : j ≤ n - (d + 1) := hjk
    have hnd_lt : n - (d + 1) < n := by omega
    have h1 : n - (d + 1) + 1 = n - d := by omega
    have ⟨hpos, hgcd⟩ := hdesc (n - (d + 1)) hnd_ge hnd_lt
    have hstep := u_succ_of_pos (k := n - (d + 1)) (by omega) hpos
    rw [h1, hgcd] at hstep
    have ih' := ih (by omega) (by omega)
    omega

theorem descent_no_small_dvd {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hz : u n = 0)
    (hdesc : ∀ k : ℕ, j ≤ k → k < n → 0 < u k ∧ Nat.gcd (u k) (3 * (k + 1) - 1) = 1)
    {d : ℕ} (hd1 : 1 < d) (hdle : d ≤ n - j) : ¬ d ∣ 3 * n + 2 := by
  intro hdvd
  let k := n - d
  have hjk : j ≤ k := by omega
  have hkn : k < n := by omega
  have huk : u k = d := by
    have h := descent_eq hj1 (le_of_lt hjn) hz hdesc k hjk (le_of_lt hkn)
    omega
  have hgcd : Nat.gcd (u k) (3 * (k + 1) - 1) = 1 := (hdesc k hjk hkn).2
  rw [huk] at hgcd
  have hrel : 3 * (k + 1) - 1 + 3 * d = 3 * n + 2 := by omega
  have hdvd_m : d ∣ 3 * (k + 1) - 1 := by
    have h3d : d ∣ 3 * d := dvd_mul_left d 3
    have hsub : 3 * (k + 1) - 1 = (3 * n + 2) - 3 * d := by omega
    rw [hsub]
    exact Nat.dvd_sub hdvd h3d
  have hdvd_gcd : d ∣ Nat.gcd d (3 * (k + 1) - 1) := Nat.dvd_gcd (dvd_refl d) hdvd_m
  rw [hgcd] at hdvd_gcd
  have := Nat.le_of_dvd (by omega) hdvd_gcd
  omega

theorem descent_prime_criterion {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) (hz : u n = 0)
    (hdesc : ∀ k : ℕ, j ≤ k → k < n → 0 < u k ∧ Nat.gcd (u k) (3 * (k + 1) - 1) = 1)
    (hsq : 3 * n + 2 < (n - j + 1) * (n - j + 1)) :
    (3 * n + 2).Prime := by
  by_contra hnp
  have hm_ne1 : 3 * n + 2 ≠ 1 := by omega
  have hmin_prime : (3 * n + 2).minFac.Prime := Nat.minFac_prime hm_ne1
  have hmin_gt1 : 1 < (3 * n + 2).minFac := hmin_prime.one_lt
  have hmin_sq : (3 * n + 2).minFac * (3 * n + 2).minFac ≤ 3 * n + 2 := by
    have h := Nat.minFac_sq_le_self (by omega : 0 < 3 * n + 2) hnp
    simpa [sq] using h
  have hmin_le : (3 * n + 2).minFac ≤ n - j := by
    by_contra hgt
    have hge : n - j + 1 ≤ (3 * n + 2).minFac := by omega
    have : (n - j + 1) * (n - j + 1) ≤ (3 * n + 2).minFac * (3 * n + 2).minFac :=
      Nat.mul_le_mul hge hge
    omega
  exact descent_no_small_dvd hj1 hjn hz hdesc hmin_gt1 hmin_le (Nat.minFac_dvd (3 * n + 2))

theorem jump_free_prime {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j < n)
    (hzj : u (j - 1) = 0) (hz : u n = 0)
    (hdesc : ∀ k : ℕ, j ≤ k → k < n → 0 < u k ∧ Nat.gcd (u k) (3 * (k + 1) - 1) = 1) :
    (3 * n + 2).Prime := by
  have huj1 : u j = 3 * (j - 1) + 2 := by
    have hs := u_succ_of_zero (k := j - 1) (by omega) hzj
    have hkj : j - 1 + 1 = j := by omega
    rw [hkj] at hs
    exact hs
  have huj2 : u j = n - j := descent_eq (by omega) (le_of_lt hjn) hz hdesc j (le_refl j) (le_of_lt hjn)
  have hnj : n - j = 3 * j - 1 := by omega
  have hsq : 3 * n + 2 < (n - j + 1) * (n - j + 1) := by
    rw [hnj]
    have h3j : 3 * j - 1 + 1 = 3 * j := by omega
    rw [h3j]
    nlinarith
  exact descent_prime_criterion (by omega) hjn hz hdesc hsq

theorem exists_max_nat {P : ℕ → Prop} [DecidablePred P] {N : ℕ}
    (h0 : ∃ j < N, P j) :
    ∃ j < N, P j ∧ ∀ k, j < k → k < N → ¬ P k := by
  induction N with
  | zero =>
    obtain ⟨j, hj, _⟩ := h0
    omega
  | succ N ih =>
    by_cases hN : P N
    · exact ⟨N, by omega, hN, fun k hk1 hk2 => by omega⟩
    · have h0' : ∃ j < N, P j := by
        obtain ⟨j, hj, hp⟩ := h0
        refine ⟨j, ?_, hp⟩
        by_contra hge
        have : j = N := by omega
        subst this
        exact hN hp
      obtain ⟨j, hj, hp, hmax⟩ := ih h0'
      refine ⟨j, by omega, hp, fun k hk1 hk2 => ?_⟩
      by_cases hkN : k = N
      · subst hkN; exact hN
      · exact hmax k hk1 (by omega)

end A186255Descent

namespace OMA.R_oeis_a186255_R1_H2_R1

open OMA.S_oeis_a186255

/-- Direct jump-to-zero case: if `n > 3000` is a zero of `u` reached from `u (n - 1) ≥ 2`
    (necessarily odd and properly dividing `3 * n - 1`), then `3 * n + 2` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → u n = 0 → 2 ≤ u (n - 1) →
    u (n - 1) % 2 = 1 → u (n - 1) ∣ 3 * n - 1 → 2 * u (n - 1) ≤ 3 * n - 1 →
    (3 * n + 2).Prime

/-- Terminal `gcd = 1` descent length bound after a nontrivial gcd jump: for any zero `n > 3000`
    with `u (n - 1) = 1` whose run contains a nontrivial gcd jump, the final jump index `j`
    satisfies `3 * n + 2 < (n - j + 1) * (n - j + 1)`. -/
def H2 : Prop :=
  ∀ n j : ℕ, 3000 < n → u n = 0 → u (n - 1) = 1 →
    j < n → 2 ≤ j → 0 < u (j - 1) →
    1 < Nat.gcd (u (j - 1)) (3 * j - 1) →
    (∀ k : ℕ, j ≤ k → k < n → 0 < u k ∧ Nat.gcd (u k) (3 * (k + 1) - 1) = 1) →
    3 * n + 2 < (n - j + 1) * (n - j + 1)

theorem main : H1 → H2 → OMA.R_oeis_a186255_R1.H2 := by
  intro h1 h2 n hn hz
  obtain ⟨hpos, hodd, hdvd, h2le⟩ := A186255Descent.zero_pred_props (by omega) hz
  by_cases hge2 : 2 ≤ u (n - 1)
  · exact h1 n hn hz hge2 hodd hdvd h2le
  · have hpred1 : u (n - 1) = 1 := by omega
    have hex : ∃ j < n, 2 ≤ j ∧
        (u (j - 1) = 0 ∨ (0 < u (j - 1) ∧ 1 < Nat.gcd (u (j - 1)) (3 * j - 1))) :=
      ⟨3, by omega, by omega, Or.inl A186255Descent.u_two⟩
    obtain ⟨j, hjn, ⟨hj2, hj_cond⟩, hj_max⟩ := A186255Descent.exists_max_nat hex
    have hdesc : ∀ k : ℕ, j ≤ k → k < n →
        0 < u k ∧ Nat.gcd (u k) (3 * (k + 1) - 1) = 1 := by
      intro k hjk hkn
      by_cases hlast : k = n - 1
      · subst hlast
        refine ⟨by omega, ?_⟩
        rw [hpred1]
        simp
      · have hk1_lt : k + 1 < n := by omega
        have hk1_gt : j < k + 1 := by omega
        have hnot := hj_max (k + 1) hk1_gt hk1_lt
        have hk1_ge2 : 2 ≤ k + 1 := by omega
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub] at hnot
        have hpos_k : 0 < u k := by
          by_contra hle0
          have h0 : u k = 0 := by omega
          exact hnot ⟨hk1_ge2, Or.inl h0⟩
        have hgcd_ne0 : 0 < Nat.gcd (u k) (3 * (k + 1) - 1) :=
          Nat.gcd_pos_of_pos_left _ hpos_k
        have hgcd_le1 : Nat.gcd (u k) (3 * (k + 1) - 1) ≤ 1 := by
          by_contra hgt1
          exact hnot ⟨hk1_ge2, Or.inr ⟨hpos_k, by omega⟩⟩
        exact ⟨hpos_k, by omega⟩
    rcases hj_cond with hzj | ⟨hupos, hgcd_gt⟩
    · exact A186255Descent.jump_free_prime hj2 hjn hzj hz hdesc
    · have hsq := h2 n j hn hz hpred1 hjn hj2 hupos hgcd_gt hdesc
      exact A186255Descent.descent_prime_criterion (by omega) hjn hz hdesc hsq

end OMA.R_oeis_a186255_R1_H2_R1
