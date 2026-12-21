import OMAReductions.R_oeis_a159578_R1

-- Step oeis-a159578.R1.H2: hypothesis H2 of reduction oeis-a159578.R1
-- Proves that a squarefree primeSum k whose prime factors are all strictly below
-- Nat.nth Nat.Prime k divides primeProduct k.

open OMA.S_oeis_a159578

private lemma primeFactors_subset_first_k_primes {k : ℕ}
    (hlt : ∀ p : ℕ, p.Prime → p ∣ primeSum k → p < Nat.nth Nat.Prime k) :
    (primeSum k).primeFactors ⊆ (Finset.range k).image (Nat.nth Nat.Prime) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  rcases hp with ⟨hprime, hdvd, _⟩
  have hp_lt : p < Nat.nth Nat.Prime k := hlt p hprime hdvd
  have hcount_lt : Nat.count Nat.Prime p < k := by
    have hlt' : Nat.nth Nat.Prime (Nat.count Nat.Prime p) < Nat.nth Nat.Prime k := by
      rwa [Nat.nth_count hprime]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp hlt'
  exact Finset.mem_image.mpr ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr hcount_lt,
    Nat.nth_count hprime⟩

theorem OMA.solution : OMA.R_oeis_a159578_R1.H2 := by
  intro k _ hsq hlt
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hsub : (primeSum k).primeFactors ⊆ (Finset.range k).image (Nat.nth Nat.Prime) :=
    primeFactors_subset_first_k_primes hlt
  have hprod_eq : ∏ p ∈ (Finset.range k).image (Nat.nth Nat.Prime), p = primeProduct k := by
    rw [Finset.prod_image (hmono.injective.injOn)]
    rfl
  rw [← Nat.prod_primeFactors_of_squarefree hsq, ← hprod_eq]
  exact Finset.prod_dvd_prod_of_subset
    (primeSum k).primeFactors ((Finset.range k).image (Nat.nth Nat.Prime)) id hsub
