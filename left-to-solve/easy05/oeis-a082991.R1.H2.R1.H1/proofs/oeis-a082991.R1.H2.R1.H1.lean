import OMAReductions.R_oeis_a082991_R1_H2_R1
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Proof of `OMA.R_oeis_a082991_R1_H2_R1.H1`: minimal period `L` of `φ ∘ σ` at `x > 1`
gives least ultimate period `2 * L` for `u x`. -/

open OMA.S_oeis_a082991

private noncomputable def step (y : ℕ) : ℕ :=
  (ArithmeticFunction.sigma 1 y).totient

private theorem sigma_one_gt_self {n : ℕ} (hn : 1 < n) : n < ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  have hsum : ∑ d ∈ ({1, n} : Finset ℕ), d ≤ ∑ d ∈ n.divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ n)] at hsum
  omega

private theorem one_lt_step {y : ℕ} (hy : 1 < y) : 1 < step y := by
  have hsig : 2 < ArithmeticFunction.sigma 1 y := by
    have := sigma_one_gt_self hy
    omega
  have heven : Even (ArithmeticFunction.sigma 1 y).totient := Nat.totient_even hsig
  have hpos : 0 < (ArithmeticFunction.sigma 1 y).totient :=
    Nat.totient_pos.mpr (by omega)
  rcases heven with ⟨k, hk⟩
  dsimp [step]
  omega

private theorem one_lt_iterate_step {x : ℕ} (hx : 1 < x) : ∀ t : ℕ, 1 < step^[t] x
  | 0 => hx
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact one_lt_step (one_lt_iterate_step hx t)

private theorem u_even_and_odd (x : ℕ) :
    ∀ t : ℕ, u x (2 * t) = step^[t] x ∧ u x (2 * t + 1) = ArithmeticFunction.sigma 1 (step^[t] x)
  | 0 => by
    constructor
    · rfl
    · simp [u]
  | t + 1 => by
    have ih := u_even_and_odd x t
    have heven : u x (2 * (t + 1)) = step^[t + 1] x := by
      have hidx : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [hidx, u]
      have hmod : (2 * t + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, ih.2]
      rw [Function.iterate_succ_apply']
      rfl
    have hodd : u x (2 * (t + 1) + 1) = ArithmeticFunction.sigma 1 (step^[t + 1] x) := by
      rw [u]
      have hmod : (2 * (t + 1)) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, heven]
    exact ⟨heven, hodd⟩

theorem OMA.solution : OMA.R_oeis_a082991_R1_H2_R1.H1 := by
  intro L hL x hx hper
  have hpt : Function.IsPeriodicPt step L x := by
    rw [← hper]
    exact Function.isPeriodicPt_minimalPeriod _ x
  refine ⟨⟨by omega, 0, fun k _ => ?_⟩, ?_⟩
  · have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with hk | hk
    · set m := k / 2
      have hk_eq : k = 2 * m := by omega
      have hkL : k + 2 * L = 2 * (m + L) := by omega
      rw [hkL, hk_eq]
      rw [(u_even_and_odd x (m + L)).1]
      rw [(u_even_and_odd x m).1]
      rw [Function.iterate_add_apply, hpt]
    · set m := k / 2
      have hk_eq : k = 2 * m + 1 := by omega
      have hkL : k + 2 * L = 2 * (m + L) + 1 := by omega
      rw [hkL, hk_eq]
      rw [(u_even_and_odd x (m + L)).2]
      rw [(u_even_and_odd x m).2]
      rw [Function.iterate_add_apply, hpt]
  · intro p ⟨hp_pos, N, hN⟩
    have hp_even : p % 2 = 0 := by
      by_contra hp_odd
      have hp1 : p % 2 = 1 := by omega
      let y := step^[N] x
      have hy : 1 < y := one_lt_iterate_step hx N
      have h2N : u x (2 * N + p) = y := by
        rw [hN (2 * N) (by omega)]
        exact (u_even_and_odd x N).1
      have h2N1 : u x (2 * N + 1 + p) = ArithmeticFunction.sigma 1 y := by
        rw [hN (2 * N + 1) (by omega)]
        exact (u_even_and_odd x N).2
      have hstep : u x (2 * N + 1 + p) = (u x (2 * N + p)).totient := by
        have hidx : 2 * N + 1 + p = (2 * N + p) + 1 := by omega
        rw [hidx, u]
        have hmod : (2 * N + p) % 2 ≠ 0 := by omega
        simp only [hmod, ↓reduceIte]
      rw [h2N1, h2N] at hstep
      have hlt1 : y.totient < y := Nat.totient_lt y hy
      have hlt2 : y < ArithmeticFunction.sigma 1 y := sigma_one_gt_self hy
      omega
    let q := p / 2
    have hq_pos : 0 < q := by omega
    let t := N * L
    have ht_ge : N ≤ 2 * t := by
      have : N ≤ N * L := Nat.le_mul_of_pos_right N hL
      omega
    have heq : u x (2 * t + p) = u x (2 * t) := hN (2 * t) ht_ge
    have hp_eq : 2 * t + p = 2 * (t + q) := by omega
    rw [hp_eq] at heq
    rw [(u_even_and_odd x (t + q)).1] at heq
    rw [(u_even_and_odd x t).1] at heq
    have hpt_t : Function.IsPeriodicPt step t x :=
      hpt.trans_dvd (dvd_mul_left L N)
    have hpt_q : Function.IsPeriodicPt step q x := by
      change step^[q] x = x
      calc step^[q] x
          = step^[q] (step^[t] x) := by rw [hpt_t]
        _ = step^[t + q] x := by
              rw [add_comm t q, Function.iterate_add_apply]
        _ = step^[t] x := heq
        _ = x := hpt_t
    have hle : L ≤ q := by
      rw [← hper]
      exact hpt_q.minimalPeriod_le hq_pos
    omega
