import IndexedCharging
import CanonicalGapSum

/-! An explicit finite counting function for the exact, zero-based Brocard target. -/

open scoped BigOperators

namespace BrocardStrengthening

noncomputable def brocardIntervalPrimeCount (n : ℕ) : ℕ :=
  ((Finset.Ioo ((n.nth Nat.Prime) ^ 2)
    (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card

noncomputable def brocardFailureIndices (P U : ℕ) : Finset ℕ :=
  (Finset.range (U + 1)).filter (fun n => 1 ≤ n ∧
    P ≤ n.nth Nat.Prime ∧ n.nth Nat.Prime ≤ U ∧ brocardIntervalPrimeCount n < 4)

noncomputable def brocardFailureCount (P U : ℕ) : ℕ :=
  (brocardFailureIndices P U).card

/-- The finite range in the definition omits no index with prime at most U. -/
theorem mem_brocardFailureIndices {n P U : ℕ} : n ∈ brocardFailureIndices P U ↔
    1 ≤ n ∧ P ≤ n.nth Nat.Prime ∧ n.nth Nat.Prime ≤ U ∧
      brocardIntervalPrimeCount n < 4 := by
  classical
  constructor
  · intro hn
    exact (Finset.mem_filter.mp hn).2
  · intro hn
    have hlower := Nat.add_two_le_nth_prime n
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega), hn⟩

/-- Every failure of the original nth-prime statement is included, with its full weight. -/
theorem brocard_failure_count_le_gap_mass (P U : ℕ) :
    (∑ n ∈ brocardFailureIndices P U, (n.nth Nat.Prime + 1)) ≤
        longGapInteriorMass ((U + 2) ^ 2) (P + 2) ∧
      (P + 1) * brocardFailureCount P U ≤
        longGapInteriorMass ((U + 2) ^ 2) (P + 2) := by
  have hindex : ∀ n ∈ brocardFailureIndices P U, 1 ≤ n :=
    fun _ hn => (mem_brocardFailureIndices.mp hn).1
  have hlower : ∀ n ∈ brocardFailureIndices P U, P ≤ n.nth Nat.Prime :=
    fun _ hn => (mem_brocardFailureIndices.mp hn).2.1
  have hupper : ∀ n ∈ brocardFailureIndices P U, n.nth Nat.Prime ≤ U :=
    fun _ hn => (mem_brocardFailureIndices.mp hn).2.2.1
  have hbad : ∀ n ∈ brocardFailureIndices P U,
      ((Finset.Ioo ((n.nth Nat.Prime) ^ 2)
        (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card < 4 :=
    fun _ hn => (mem_brocardFailureIndices.mp hn).2.2.2
  obtain ⟨G, hG, hweight, hcount⟩ := finite_indexed_failures_charged_to_long_gaps
    (brocardFailureIndices P U) P U hindex hlower hupper hbad
  have hmass := gap_interiors_le_canonical_mass G ((U + 2) ^ 2) (P + 2)
    (fun d hd => ⟨(hG d hd).1, Nat.le_of_lt (hG d hd).2.1, (hG d hd).2.2⟩)
  exact ⟨le_trans hweight hmass, le_trans hcount hmass⟩

/-- A sufficient condition for the exact Brocard conclusion throughout a finite prime range. -/
theorem brocard_on_prime_range_of_small_gap_mass (P U : ℕ)
    (hmass : longGapInteriorMass ((U + 2) ^ 2) (P + 2) < P + 1) :
    ∀ n : ℕ, 1 ≤ n → P ≤ n.nth Nat.Prime → n.nth Nat.Prime ≤ U →
      4 ≤ brocardIntervalPrimeCount n := by
  intro n hn hP hU
  by_contra hcount
  have hbad : brocardIntervalPrimeCount n < 4 := by omega
  have hmem : n ∈ brocardFailureIndices P U :=
    mem_brocardFailureIndices.mpr ⟨hn, hP, hU, hbad⟩
  have hpos : 1 ≤ brocardFailureCount P U :=
    Finset.card_pos.mpr ⟨n, hmem⟩
  have hbound := (brocard_failure_count_le_gap_mass P U).2
  have hmul := Nat.mul_le_mul_left (P + 1) hpos
  omega

#print axioms mem_brocardFailureIndices
#print axioms brocard_failure_count_le_gap_mass
#print axioms brocard_on_prime_range_of_small_gap_mass

end BrocardStrengthening
