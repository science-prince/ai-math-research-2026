import NthPrimeBridge
import PrimeGapFromBrocardFailure
import AdaptiveBlock

namespace BrocardStrengthening

/-- The long-gap consequence with exactly the zero-based nth-prime input. -/
theorem nth_brocard_failure_produces_long_gap (n : ℕ) (hn : 1 ≤ n)
    (hbad : ((Finset.Ioo ((n.nth Nat.Prime) ^ 2)
      (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card < 4) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧
      r < (n.nth Nat.Prime + 2) ^ 2 ∧
      n.nth Nat.Prime + 2 ≤ s - r ∧ r < (s - r) ^ 2 ∧
      ∀ t : ℕ, r < t → t < s → ¬ t.Prime := by
  have hprime := Nat.add_two_le_nth_prime n
  have hp : 3 ≤ n.nth Nat.Prime := by omega
  obtain ⟨_j, r, s, hr, hs, hra, hab, htop, hgap, hrsq, hbetween⟩ :=
    brocardFailure_produces_long_gap (n.nth Nat.Prime) ((n + 1).nth Nat.Prime)
      hp (nth_prime_succ_gap_at_least_two n hn) hbad
  exact ⟨r, s, hr, hs, lt_of_le_of_lt (le_trans hra hab) htop,
    hgap, hrsq, hbetween⟩

/-- A local exclusion of the necessary long-gap event suffices for Brocard at n. -/
theorem nth_brocard_of_no_long_gap (n : ℕ) (hn : 1 ≤ n)
    (hgap : ∀ r s : ℕ, r.Prime → s.Prime →
      r < (n.nth Nat.Prime + 2) ^ 2 →
      (∀ t : ℕ, r < t → t < s → ¬ t.Prime) →
      n.nth Nat.Prime + 2 ≤ s - r → (s - r) ^ 2 ≤ r) :
    4 ≤ ((Finset.Ioo ((n.nth Nat.Prime) ^ 2)
      (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card := by
  by_contra hnot
  have hbad : ((Finset.Ioo ((n.nth Nat.Prime) ^ 2)
      (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card < 4 := by omega
  obtain ⟨r, s, hr, hs, hloc, hlarge, hrsq, hbetween⟩ :=
    nth_brocard_failure_produces_long_gap n hn hbad
  have hcontra := hgap r s hr hs hloc hbetween hlarge
  omega

/-- The stronger gap obstruction retains the full squared interval width. -/
theorem nth_brocard_failure_produces_adaptive_long_gap (n : ℕ) (hn : 1 ≤ n)
    (hbad : ((Finset.Ioo ((n.nth Nat.Prime) ^ 2)
      (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card < 4) :
    let p := n.nth Nat.Prime
    let q := (n + 1).nth Nat.Prime
    let L := (q ^ 2 - p ^ 2) / 4
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧
      r ≤ p ^ 2 + 3 * L ∧ L + 1 ≤ s - r ∧ r < (s - r) ^ 2 ∧
      ∀ t : ℕ, r < t → t < s → ¬ t.Prime := by
  have hprime := Nat.add_two_le_nth_prime n
  have hp : 3 ≤ n.nth Nat.Prime := by omega
  obtain ⟨_j, r, s, hr, hs, hrs, _hra, _hend, hloc, hgap, hrsq, hbetween⟩ :=
    brocardFailure_produces_adaptive_long_gap
      (n.nth Nat.Prime) ((n + 1).nth Nat.Prime) hp
      (nth_prime_succ_gap_at_least_two n hn) hbad
  exact ⟨r, s, hr, hs, hrs, hloc, hgap, hrsq, hbetween⟩

#print axioms nth_brocard_failure_produces_long_gap
#print axioms nth_brocard_of_no_long_gap
#print axioms nth_brocard_failure_produces_adaptive_long_gap

end BrocardStrengthening
