import NthPrimeConsequence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace BrocardStrengthening

/-- An explicit, kernel-checked short-prime cover below 1000. -/
theorem prime_within_43_below_1000 (r : ℕ) (hr : 2 ≤ r) (hcut : r < 1000) :
    ∃ t : ℕ, t.Prime ∧ r < t ∧ t ≤ r + 43 := by
  by_cases h0 : r < 43
  · exact ⟨43, by norm_num, h0, by omega⟩
  by_cases h1 : r < 83
  · exact ⟨83, by norm_num, h1, by omega⟩
  by_cases h2 : r < 113
  · exact ⟨113, by norm_num, h2, by omega⟩
  by_cases h3 : r < 151
  · exact ⟨151, by norm_num, h3, by omega⟩
  by_cases h4 : r < 193
  · exact ⟨193, by norm_num, h4, by omega⟩
  by_cases h5 : r < 233
  · exact ⟨233, by norm_num, h5, by omega⟩
  by_cases h6 : r < 271
  · exact ⟨271, by norm_num, h6, by omega⟩
  by_cases h7 : r < 313
  · exact ⟨313, by norm_num, h7, by omega⟩
  by_cases h8 : r < 353
  · exact ⟨353, by norm_num, h8, by omega⟩
  by_cases h9 : r < 389
  · exact ⟨389, by norm_num, h9, by omega⟩
  by_cases h10 : r < 431
  · exact ⟨431, by norm_num, h10, by omega⟩
  by_cases h11 : r < 467
  · exact ⟨467, by norm_num, h11, by omega⟩
  by_cases h12 : r < 509
  · exact ⟨509, by norm_num, h12, by omega⟩
  by_cases h13 : r < 547
  · exact ⟨547, by norm_num, h13, by omega⟩
  by_cases h14 : r < 587
  · exact ⟨587, by norm_num, h14, by omega⟩
  by_cases h15 : r < 619
  · exact ⟨619, by norm_num, h15, by omega⟩
  by_cases h16 : r < 661
  · exact ⟨661, by norm_num, h16, by omega⟩
  by_cases h17 : r < 701
  · exact ⟨701, by norm_num, h17, by omega⟩
  by_cases h18 : r < 743
  · exact ⟨743, by norm_num, h18, by omega⟩
  by_cases h19 : r < 773
  · exact ⟨773, by norm_num, h19, by omega⟩
  by_cases h20 : r < 811
  · exact ⟨811, by norm_num, h20, by omega⟩
  by_cases h21 : r < 853
  · exact ⟨853, by norm_num, h21, by omega⟩
  by_cases h22 : r < 887
  · exact ⟨887, by norm_num, h22, by omega⟩
  by_cases h23 : r < 929
  · exact ⟨929, by norm_num, h23, by omega⟩
  by_cases h24 : r < 967
  · exact ⟨967, by norm_num, h24, by omega⟩
  exact ⟨1009, by norm_num, by omega, by omega⟩

/-- A concrete, sufficient square-root prime-gap criterion for the open tail.
The gap bound is an explicit unproved hypothesis, not an imported axiom. -/
theorem brocard_tail_of_square_root_gap_bound
    (hlarge : ∀ r s : ℕ, r.Prime → s.Prime → r < s → 1000 ≤ r →
      (∀ t : ℕ, r < t → t < s → ¬ t.Prime) → (s - r) ^ 2 ≤ r) :
    ∀ n : ℕ, 40 ≤ n →
      4 ≤ ((Finset.Ioo ((n.nth Nat.Prime) ^ 2)
        (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card := by
  intro n hn
  by_contra hnot
  have hbad : ((Finset.Ioo ((n.nth Nat.Prime) ^ 2)
      (((n + 1).nth Nat.Prime) ^ 2)).filter Nat.Prime).card < 4 := by omega
  obtain ⟨r, s, hr, hs, _hloc, hgap, hrsq, hbetween⟩ :=
    nth_brocard_failure_produces_long_gap n (by omega) hbad
  have hnprime := Nat.add_two_le_nth_prime n
  have hrs : r < s := by omega
  by_cases hrlarge : 1000 ≤ r
  · have hbound := hlarge r s hr hs hrs hrlarge hbetween
    omega
  · obtain ⟨t, ht, hrt, htr⟩ := prime_within_43_below_1000 r hr.two_le (by omega)
    have hst : s ≤ t := by
      by_contra hnotst
      exact hbetween t hrt (by omega) ht
    omega

#print axioms prime_within_43_below_1000
#print axioms brocard_tail_of_square_root_gap_bound

end BrocardStrengthening

