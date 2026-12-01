import FormalConjectures.Wikipedia.MaximalPrimeGap

/-!
# Infinitely many record prime gaps

The factorial construction is classical and is also used in the supplied reference proof
(Formal Conjectures / open-math-agents, Apache-2.0). The independent simplification here
proves that the values of the record gaps are unbounded, dispensing with a maximum
over an initial segment of indices.
-/

open MaximalPrimeGap Nat

theorem OMA.solution : type_of% @MaximalPrimeGap.infinite_maximalPrimeGapIndex := by
  apply Set.Infinite.of_image (f := primeGap)
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  have hex : ∃ n, M < primeGap n := by
    set F := (M + 1)!
    set c := count Nat.Prime (F + 2)
    have hc : 0 < c := by
      apply (lt_nth_iff_count_lt infinite_setOfPred_prime).2
      rw [nth_prime_zero_eq_two]
      have := factorial_pos (M + 1)
      omega
    have hl : nth Nat.Prime (c - 1) < F + 2 := nth_lt_of_lt_count (by omega)
    have hu : F + 2 ≤ nth Nat.Prime c := le_nth_count infinite_setOfPred_prime _
    refine ⟨c - 1, ?_⟩
    by_contra! h
    rw [primeGap, show c - 1 + 1 = c by omega] at h
    set d := nth Nat.Prime c - F
    have hd : d ∣ nth Nat.Prime c := by
      rw [show nth Nat.Prime c = F + d by omega]
      exact (dvd_factorial (by omega) (by omega)).add dvd_rfl
    rcases (prime_nth_prime c).eq_one_or_self_of_dvd d hd with h1 | h2 <;>
      (have := factorial_pos (M + 1); omega)
  exact ⟨primeGap (Nat.find hex),
    ⟨Nat.find hex, fun m hm => (not_lt.1 (Nat.find_min hex hm)).trans_lt (Nat.find_spec hex), rfl⟩,
    Nat.find_spec hex⟩
