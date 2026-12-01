import PrimeGapFromBrocardFailure
import Mathlib.Tactic.Linarith

/-!
Adaptive four-block reduction for a Brocard interval with fewer than four primes.

The only local import is the already verified elementary, Mathlib-only module
`PrimeGapFromBrocardFailure`; no conjecture or analytic hypothesis is imported.
All intervals here are intervals of natural numbers.  The four blocks are
`(a + j * L, a + (j + 1) * L]`, with `j : Fin 4`.
-/

namespace BrocardStrengthening

/-- Four equal disjoint blocks cannot all contain a prime when the ambient open
interval has fewer than four primes and its right endpoint is not prime.
No positivity assumption on `L` is required: a block of length zero is empty. -/
theorem fourBlock_has_primeFree_block (a b L : ℕ)
    (hcover : a + 4 * L ≤ b) (hb : ¬ b.Prime)
    (hcount : ((Finset.Ioo a b).filter Nat.Prime).card < 4) :
    ∃ j : Fin 4, ∀ x : ℕ,
      a + j.val * L < x → x ≤ a + (j.val + 1) * L → ¬ x.Prime := by
  classical
  let S : Finset ℕ := (Finset.Ioo a b).filter Nat.Prime
  have hmem (x : ℕ) (hx : x.Prime) (hlo : a < x) (hhi : x ≤ a + 4 * L) :
      x ∈ S := by
    have hxb : x < b := by
      by_contra hn
      have heq : x = b := by omega
      exact hb (heq ▸ hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, hxb⟩, hx⟩
  by_contra! h
  obtain ⟨x0, hx0L, hx0U, hx0P⟩ := h ⟨0, by decide⟩
  obtain ⟨x1, hx1L, hx1U, hx1P⟩ := h ⟨1, by decide⟩
  obtain ⟨x2, hx2L, hx2U, hx2P⟩ := h ⟨2, by decide⟩
  obtain ⟨x3, hx3L, hx3U, hx3P⟩ := h ⟨3, by decide⟩
  have hx0L' : a < x0 := by simpa using hx0L
  have hx0U' : x0 ≤ a + L := by simpa using hx0U
  have hx1L' : a + L < x1 := by simpa using hx1L
  have hx1U' : x1 ≤ a + 2 * L := by simpa using hx1U
  have hx2L' : a + 2 * L < x2 := by simpa using hx2L
  have hx2U' : x2 ≤ a + 3 * L := by simpa using hx2U
  have hx3L' : a + 3 * L < x3 := by simpa using hx3L
  have hx3U' : x3 ≤ a + 4 * L := by simpa using hx3U
  have hfour : 3 < S.card := Finset.three_lt_card.mpr
    ⟨x0, hmem x0 hx0P hx0L' (by omega),
      x1, hmem x1 hx1P (by omega) (by omega),
      x2, hmem x2 hx2P (by omega) (by omega),
      x3, hmem x3 hx3P (by omega) hx3U',
      (by omega), (by omega), (by omega),
      (by omega), (by omega), (by omega)⟩
  have hsmall : S.card < 4 := hcount
  omega

/-- The empty block lies between actual consecutive primes; the left prime is
at most `a + 3 * L`, and their gap is at least `L + 1`. -/
theorem fourBlock_produces_consecutive_gap (a b L : ℕ) (ha : 2 ≤ a)
    (hcover : a + 4 * L ≤ b) (hb : ¬ b.Prime)
    (hcount : ((Finset.Ioo a b).filter Nat.Prime).card < 4) :
    ∃ j : Fin 4, ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧
      r ≤ a + j.val * L ∧ a + (j.val + 1) * L < s ∧
      r ≤ a + 3 * L ∧ L + 1 ≤ s - r ∧
      ∀ t : ℕ, r < t → t < s → ¬ t.Prime := by
  obtain ⟨j, hj⟩ := fourBlock_has_primeFree_block a b L hcover hb hcount
  have hend : (a + j.val * L) + L = a + (j.val + 1) * L := by ring
  have hstart : 2 ≤ a + j.val * L := by omega
  have hfree : ∀ x : ℕ, a + j.val * L < x →
      x ≤ (a + j.val * L) + L → ¬ x.Prime := by
    intro x hxL hxU
    exact hj x hxL (by simpa only [hend] using hxU)
  obtain ⟨r, s, hr, hs, hra, hends, hgap, hbetween⟩ :=
    primeFreeRun_to_gap (a + j.val * L) L hstart hfree
  have hj3 : j.val ≤ 3 := by omega
  have hbound : a + j.val * L ≤ a + 3 * L :=
    Nat.add_le_add_left (Nat.mul_le_mul_right L hj3) a
  exact ⟨j, r, s, hr, hs, by omega, hra, by simpa only [hend] using hends,
    hra.trans hbound, by omega, hbetween⟩

/-- The floor of one quarter of the squared interval width fits four blocks
inside the interval.  Equality of `p` and `q` is allowed. -/
theorem adaptive_four_blocks_fit (p q : ℕ) (hpq : p ≤ q) :
    p ^ 2 + 4 * ((q ^ 2 - p ^ 2) / 4) ≤ q ^ 2 := by
  have hsquare : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hpq 2
  have hdiv := Nat.div_mul_le_self (q ^ 2 - p ^ 2) 4
  omega

/-- For an interval at least as wide as `(p^2, (p+2)^2)`, the adaptive
block length improves (or matches) the old length `p + 1`. -/
theorem adaptive_length_lower_bound (p q : ℕ) (hpq : p + 2 ≤ q) :
    p + 1 ≤ (q ^ 2 - p ^ 2) / 4 := by
  have hwide : p ^ 2 + 4 * (p + 1) ≤ q ^ 2 := by
    calc
      p ^ 2 + 4 * (p + 1) = (p + 2) ^ 2 := by ring
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hpq 2
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  omega

/-- The adaptive prime-free block uses the actual width `q^2 - p^2`.
Neither primality of `p,q` nor a strict inequality between them is required. -/
theorem brocardFailure_has_adaptive_primeFree_block (p q : ℕ) (hpq : p ≤ q)
    (hcount : ((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card < 4) :
    ∃ j : Fin 4, ∀ x : ℕ,
      p ^ 2 + j.val * ((q ^ 2 - p ^ 2) / 4) < x →
      x ≤ p ^ 2 + (j.val + 1) * ((q ^ 2 - p ^ 2) / 4) → ¬ x.Prime := by
  exact fourBlock_has_primeFree_block (p ^ 2) (q ^ 2) ((q ^ 2 - p ^ 2) / 4)
    (adaptive_four_blocks_fit p q hpq) (Nat.Prime.not_prime_pow (by decide)) hcount

/-- A failed Brocard count gives actual consecutive primes with gap at least
`floor((q^2-p^2)/4)+1`, even under the weaker assumption `p ≤ q`. -/
theorem brocardFailure_produces_adaptive_gap (p q : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q)
    (hcount : ((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card < 4) :
    ∃ j : Fin 4, ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧
      r ≤ p ^ 2 + j.val * ((q ^ 2 - p ^ 2) / 4) ∧
      p ^ 2 + (j.val + 1) * ((q ^ 2 - p ^ 2) / 4) < s ∧
      r ≤ p ^ 2 + 3 * ((q ^ 2 - p ^ 2) / 4) ∧
      (q ^ 2 - p ^ 2) / 4 + 1 ≤ s - r ∧
      ∀ t : ℕ, r < t → t < s → ¬ t.Prime := by
  have hstart : 2 ≤ p ^ 2 := by
    have : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
    omega
  exact fourBlock_produces_consecutive_gap (p ^ 2) (q ^ 2)
    ((q ^ 2 - p ^ 2) / 4) hstart (adaptive_four_blocks_fit p q hpq)
    (Nat.Prime.not_prime_pow (by decide)) hcount

/-- The adaptive gap also satisfies the root-free long-gap criterion
`r < (s-r)^2`, as well as every block-containment bound above. -/
theorem brocardFailure_produces_adaptive_long_gap (p q : ℕ) (hp : 3 ≤ p)
    (hpq : p + 2 ≤ q)
    (hcount : ((Finset.Ioo (p ^ 2) (q ^ 2)).filter Nat.Prime).card < 4) :
    ∃ j : Fin 4, ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧
      r ≤ p ^ 2 + j.val * ((q ^ 2 - p ^ 2) / 4) ∧
      p ^ 2 + (j.val + 1) * ((q ^ 2 - p ^ 2) / 4) < s ∧
      r ≤ p ^ 2 + 3 * ((q ^ 2 - p ^ 2) / 4) ∧
      (q ^ 2 - p ^ 2) / 4 + 1 ≤ s - r ∧
      r < (s - r) ^ 2 ∧
      ∀ t : ℕ, r < t → t < s → ¬ t.Prime := by
  obtain ⟨j, r, s, hr, hs, hrs, hra, hends, hrbound, hgap, hbetween⟩ :=
    brocardFailure_produces_adaptive_gap p q (by omega) (by omega) hcount
  let L := (q ^ 2 - p ^ 2) / 4
  have hL : p + 1 ≤ L := adaptive_length_lower_bound p q hpq
  have hpMul : p * (p + 1) ≤ p * L := Nat.mul_le_mul_left p hL
  have hLMul : (p + 1) * L ≤ L * L := Nat.mul_le_mul_right L hL
  have hcut : p ^ 2 + 3 * L < (L + 1) ^ 2 := by nlinarith
  have hsq : (L + 1) ^ 2 ≤ (s - r) ^ 2 := Nat.pow_le_pow_left hgap 2
  have hroot : r < (s - r) ^ 2 := lt_of_le_of_lt hrbound (hcut.trans_le hsq)
  exact ⟨j, r, s, hr, hs, hrs, hra, hends, hrbound, hgap, hroot, hbetween⟩

#print axioms fourBlock_has_primeFree_block
#print axioms fourBlock_produces_consecutive_gap
#print axioms adaptive_four_blocks_fit
#print axioms adaptive_length_lower_bound
#print axioms brocardFailure_has_adaptive_primeFree_block
#print axioms brocardFailure_produces_adaptive_gap
#print axioms brocardFailure_produces_adaptive_long_gap

end BrocardStrengthening
