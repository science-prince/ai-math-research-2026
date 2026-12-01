import FiniteCharging

/-! Canonical finite large-gap mass, independent of choices of empty blocks. -/

open scoped BigOperators

namespace BrocardStrengthening

theorem exists_prime_above (r : ℕ) : ∃ s : ℕ, r < s ∧ s.Prime := by
  obtain ⟨s, hs, hsp⟩ := Nat.exists_infinite_primes (r + 1)
  exact ⟨s, by omega, hsp⟩

noncomputable def nextPrimeAbove (r : ℕ) : ℕ :=
  Nat.find (exists_prime_above r)

theorem nextPrimeAbove_spec (r : ℕ) :
    r < nextPrimeAbove r ∧ (nextPrimeAbove r).Prime :=
  Nat.find_spec (exists_prime_above r)

theorem nextPrimeAbove_le {r s : ℕ} (hrs : r < s) (hs : s.Prime) :
    nextPrimeAbove r ≤ s :=
  Nat.find_min' (exists_prime_above r) ⟨hrs, hs⟩

theorem consecutive_gap_right_eq {d : ℕ × ℕ} (hd : ConsecutivePrimeGap d) :
    nextPrimeAbove d.1 = d.2 := by
  have hnext := nextPrimeAbove_spec d.1
  have hle := nextPrimeAbove_le hd.2.2.1 hd.2.1
  by_contra hne
  exact hd.2.2.2 _ hnext.1 (lt_of_le_of_ne hle hne) hnext.2

theorem consecutive_gap_first_injective (G : Finset (ℕ × ℕ))
    (hG : ∀ d ∈ G, ConsecutivePrimeGap d) : Set.InjOn Prod.fst (G : Set (ℕ × ℕ)) := by
  intro d hd e he hde
  apply Prod.ext hde
  calc
    d.2 = nextPrimeAbove d.1 := (consecutive_gap_right_eq (hG d hd)).symm
    _ = nextPrimeAbove e.1 := congrArg nextPrimeAbove hde
    _ = e.2 := consecutive_gap_right_eq (hG e he)

noncomputable def longGapStarts (X D : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun r =>
    r.Prime ∧ D ≤ nextPrimeAbove r - r ∧ r < (nextPrimeAbove r - r) ^ 2)

/-- Interior integers in all square-root-scale gaps with left endpoint at most X. -/
noncomputable def longGapInteriorMass (X D : ℕ) : ℕ :=
  ∑ r ∈ longGapStarts X D, (nextPrimeAbove r - r - 1)

theorem longGapInteriorMass_mono {X Y D E : ℕ} (hXY : X ≤ Y) (hED : E ≤ D) :
    longGapInteriorMass X D ≤ longGapInteriorMass Y E := by
  classical
  apply Finset.sum_le_sum_of_subset
  intro r hr
  obtain ⟨hrX, hrp, hrD, hrsq⟩ := Finset.mem_filter.mp hr
  have hrX' := Finset.mem_range.mp hrX
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hrp, le_trans hED hrD, hrsq⟩

theorem gap_interiors_le_canonical_mass (G : Finset (ℕ × ℕ)) (X D : ℕ)
    (hG : ∀ d ∈ G, ConsecutivePrimeGap d ∧ d.1 ≤ X ∧
      D ≤ d.2 - d.1 ∧ d.1 < (d.2 - d.1) ^ 2) :
    (∑ d ∈ G, (d.2 - d.1 - 1)) ≤ longGapInteriorMass X D := by
  classical
  have hinj := consecutive_gap_first_injective G (fun d hd => (hG d hd).1)
  have hsubset : G.image Prod.fst ⊆ longGapStarts X D := by
    intro r hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
    have hspec := hG d hd
    have heq := consecutive_gap_right_eq hspec.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), hspec.1.1, ?_, ?_⟩
    · simpa only [heq] using hspec.2.2.1
    · simpa only [heq] using hspec.2.2.2
  have hsum : (∑ r ∈ G.image Prod.fst, (nextPrimeAbove r - r - 1)) =
      ∑ d ∈ G, (d.2 - d.1 - 1) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro d hd
    rw [consecutive_gap_right_eq (hG d hd).1]
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset hsubset

/-- Choice-free RHS for the finite charging theorem; no analytic input is assumed. -/
theorem finite_failures_le_canonical_mass (F : Finset ℕ)
    (q : ℕ → ℕ) (P U : ℕ)
    (hprime : ∀ p ∈ F, p.Prime) (hthree : ∀ p ∈ F, 3 ≤ p)
    (hlower : ∀ p ∈ F, P ≤ p) (hupper : ∀ p ∈ F, p ≤ U)
    (hstep : ∀ p ∈ F, p + 2 ≤ q p)
    (hbad : ∀ p ∈ F,
      ((Finset.Ioo (p ^ 2) ((q p) ^ 2)).filter Nat.Prime).card < 4) :
    (∑ p ∈ F, (p + 1)) ≤ longGapInteriorMass ((U + 2) ^ 2) (P + 2) ∧
      (P + 1) * F.card ≤ longGapInteriorMass ((U + 2) ^ 2) (P + 2) := by
  obtain ⟨G, hG, hweight, hcount⟩ := finite_failures_charged_to_long_gaps
    F q P U hprime hthree hlower hupper hstep hbad
  have hmass := gap_interiors_le_canonical_mass G ((U + 2) ^ 2) (P + 2)
    (fun d hd => ⟨(hG d hd).1, Nat.le_of_lt (hG d hd).2.1, (hG d hd).2.2⟩)
  exact ⟨le_trans hweight hmass, le_trans hcount hmass⟩

/-- A strict mass budget rules out even one failure in a specified prime range. -/
theorem no_failures_of_small_gap_mass (F : Finset ℕ)
    (q : ℕ → ℕ) (P U : ℕ)
    (hprime : ∀ p ∈ F, p.Prime) (hthree : ∀ p ∈ F, 3 ≤ p)
    (hlower : ∀ p ∈ F, P ≤ p) (hupper : ∀ p ∈ F, p ≤ U)
    (hstep : ∀ p ∈ F, p + 2 ≤ q p)
    (hbad : ∀ p ∈ F,
      ((Finset.Ioo (p ^ 2) ((q p) ^ 2)).filter Nat.Prime).card < 4)
    (hmass : longGapInteriorMass ((U + 2) ^ 2) (P + 2) < P + 1) : F = ∅ := by
  have hbound := (finite_failures_le_canonical_mass
    F q P U hprime hthree hlower hupper hstep hbad).2
  apply Finset.card_eq_zero.mp
  by_contra hne
  have hpos : 1 ≤ F.card := by omega
  have hmul := Nat.mul_le_mul_left (P + 1) hpos
  omega

#print axioms consecutive_gap_right_eq
#print axioms longGapInteriorMass_mono
#print axioms gap_interiors_le_canonical_mass
#print axioms finite_failures_le_canonical_mass
#print axioms no_failures_of_small_gap_mass

end BrocardStrengthening
