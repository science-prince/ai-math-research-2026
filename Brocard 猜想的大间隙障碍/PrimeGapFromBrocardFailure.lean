import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
An isolated Lean formalization of the elementary long-gap reduction.
-/
namespace BrocardStrengthening

/-- A prime-free run of length L is contained in a gap between consecutive primes. -/
theorem primeFreeRun_to_gap (a L : ℕ) (ha : 2 ≤ a)
    (hfree : ∀ x : ℕ, a < x → x ≤ a + L → ¬ x.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ a ∧ a + L < s ∧
      L < s - r ∧ ∀ t : ℕ, r < t → t < s → ¬ t.Prime := by
  classical
  let r := Nat.findGreatest Nat.Prime a
  have hr : r.Prime := by
    dsimp [r]
    exact Nat.findGreatest_spec (m := 2) (n := a) (by omega) Nat.prime_two
  have hra : r ≤ a := by
    dsimp [r]
    exact Nat.findGreatest_le _
  let hs : ∃ n : ℕ, a + L < n ∧ n.Prime := by
    obtain ⟨s, hle, hsp⟩ := Nat.exists_infinite_primes (a + L + 1)
    exact ⟨s, by omega, hsp⟩
  let s := Nat.find hs
  have hsp : s.Prime := (Nat.find_spec hs).2
  have hsl : a + L < s := (Nat.find_spec hs).1
  have hgap : L < s - r := by omega
  have hbetween : ∀ t : ℕ, r < t → t < s → ¬ t.Prime := by
    intro t hrt hts ht
    by_cases hta : t ≤ a
    · exact Nat.findGreatest_is_greatest hrt hta ht
    · by_cases hte : t ≤ a + L
      · exact hfree t (by omega) hte ht
      · have hmin : s ≤ t := Nat.find_min' hs ⟨by omega, ht⟩
        omega
  exact ⟨r, s, hr, hsp, hra, hsl, hgap, hbetween⟩

/--
A Brocard interval with at most three primes contains a prime-free run of p+1 integers.
The four candidate blocks are the disjoint half-open integer intervals
(p^2+j(p+1), p^2+(j+1)(p+1)] for j=0,1,2,3.
-/
theorem brocardFailure_has_primeFree_block (p q : ℕ) (_hp : 3 ≤ p)
    (hpq : p + 2 ≤ q)
    (hcount : ((Finset.Ioo (p^2) (q^2)).filter Nat.Prime).card < 4) :
    ∃ j : Fin 4, ∀ x : ℕ,
      p^2 + j.val * (p + 1) < x →
      x ≤ p^2 + (j.val + 1) * (p + 1) →
      ¬ x.Prime := by
  classical
  let S : Finset ℕ := (Finset.Ioo (p^2) (q^2)).filter Nat.Prime
  have hNoFour : ¬ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    intro hfour
    have hlarge : 3 < S.card := (Finset.three_lt_card).2 hfour
    have hcount' : S.card < 4 := by simpa [S] using hcount
    omega
  by_contra! h
  obtain ⟨x0, hx0L, hx0U, hx0P⟩ := h ⟨0, by decide⟩
  obtain ⟨x1, hx1L, hx1U, hx1P⟩ := h ⟨1, by decide⟩
  obtain ⟨x2, hx2L, hx2U, hx2P⟩ := h ⟨2, by decide⟩
  obtain ⟨x3, hx3L, hx3U, hx3P⟩ := h ⟨3, by decide⟩
  have hx0L' : p^2 < x0 := by simpa using hx0L
  have hx0U' : x0 ≤ p^2 + (p + 1) := by simpa using hx0U
  have hx1L' : p^2 + (p + 1) < x1 := by simpa using hx1L
  have hx1U' : x1 ≤ p^2 + 2 * (p + 1) := by simpa using hx1U
  have hx2L' : p^2 + 2 * (p + 1) < x2 := by simpa using hx2L
  have hx2U' : x2 ≤ p^2 + 3 * (p + 1) := by simpa using hx2U
  have hx3L' : p^2 + 3 * (p + 1) < x3 := by simpa using hx3L
  have hx3U' : x3 ≤ p^2 + 4 * (p + 1) := by simpa using hx3U
  have htop : p^2 + 4 * (p + 1) = (p + 2)^2 := by ring1
  have htopq : (p + 2)^2 ≤ q^2 := Nat.pow_le_pow_left hpq 2
  have htopComposite : ¬ ((p + 2)^2).Prime := by
    exact Nat.Prime.not_prime_pow (n := 2) (by omega)
  have hx0Top : x0 ≤ (p + 2)^2 := by
    calc
      x0 ≤ p^2 + (p + 1) := hx0U'
      _ ≤ p^2 + 4 * (p + 1) := by omega
      _ = (p + 2)^2 := htop
  have hx1Top : x1 ≤ (p + 2)^2 := by
    calc
      x1 ≤ p^2 + 2 * (p + 1) := hx1U'
      _ ≤ p^2 + 4 * (p + 1) := by omega
      _ = (p + 2)^2 := htop
  have hx2Top : x2 ≤ (p + 2)^2 := by
    calc
      x2 ≤ p^2 + 3 * (p + 1) := hx2U'
      _ ≤ p^2 + 4 * (p + 1) := by omega
      _ = (p + 2)^2 := htop
  have hx3Top : x3 ≤ (p + 2)^2 := by simpa [htop] using hx3U'
  have hx0U'' : x0 < (p + 2)^2 := by
    by_contra hn
    have heq : x0 = (p + 2)^2 := by omega
    exact htopComposite (heq ▸ hx0P)
  have hx1U'' : x1 < (p + 2)^2 := by
    by_contra hn
    have heq : x1 = (p + 2)^2 := by omega
    exact htopComposite (heq ▸ hx1P)
  have hx2U'' : x2 < (p + 2)^2 := by
    by_contra hn
    have heq : x2 = (p + 2)^2 := by omega
    exact htopComposite (heq ▸ hx2P)
  have hx3U'' : x3 < (p + 2)^2 := by
    by_contra hn
    have heq : x3 = (p + 2)^2 := by omega
    exact htopComposite (heq ▸ hx3P)
  have h01 : x0 < x1 := by omega
  have h12 : x1 < x2 := by omega
  have h23 : x2 < x3 := by omega
  have h02 : x0 < x2 := by omega
  have h03 : x0 < x3 := by omega
  have h13 : x1 < x3 := by omega
  have hmem (x : ℕ) (hx : x.Prime) (hL : p^2 < x) (hU : x < q^2) : x ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨hL, hU⟩, hx⟩
  apply hNoFour
  exact ⟨x0, hmem x0 hx0P hx0L' (lt_of_lt_of_le hx0U'' htopq),
    x1, hmem x1 hx1P (by omega) (lt_of_lt_of_le hx1U'' htopq),
    x2, hmem x2 hx2P (by omega) (lt_of_lt_of_le hx2U'' htopq),
    x3, hmem x3 hx3P (by omega) (lt_of_lt_of_le hx3U'' htopq),
    (ne_of_lt h01), (ne_of_lt h02), (ne_of_lt h03),
    (ne_of_lt h12), (ne_of_lt h13), (ne_of_lt h23)⟩

/-- The prime-free block forces an actual consecutive-prime gap longer than p+1. -/
theorem brocardFailure_produces_long_gap (p q : ℕ) (hp : 3 ≤ p)
    (hpq : p + 2 ≤ q)
    (hcount : ((Finset.Ioo (p^2) (q^2)).filter Nat.Prime).card < 4) :
    ∃ j : Fin 4, ∃ r s : ℕ, r.Prime ∧ s.Prime ∧
      r ≤ p^2 + j.val * (p + 1) ∧
      p^2 + j.val * (p + 1) ≤ p^2 + 3 * (p + 1) ∧
      p^2 + 3 * (p + 1) < (p + 2)^2 ∧ p + 2 ≤ s - r ∧
      r < (s - r)^2 ∧ ∀ t : ℕ, r < t → t < s → ¬ t.Prime := by
  obtain ⟨j, hj⟩ := brocardFailure_has_primeFree_block p q hp hpq hcount
  let a := p^2 + j.val * (p + 1)
  have hend : a + (p + 1) = p^2 + (j.val + 1) * (p + 1) := by
    dsimp [a]
    ring1
  have ha : 2 ≤ a := by
    dsimp [a]
    have hpSq : 4 ≤ p^2 := Nat.pow_le_pow_left (by omega : 2 ≤ p) 2
    omega
  have hfree : ∀ x : ℕ, a < x → x ≤ a + (p + 1) → ¬ x.Prime := by
    intro x hxL hxU
    apply hj x
    · simpa [a] using hxL
    · rw [hend] at hxU
      exact hxU
  obtain ⟨r, s, hr, hs, hra, hgapEnd, hgap, hbetween⟩ :=
    primeFreeRun_to_gap a (p + 1) ha hfree
  have haBound : a ≤ p^2 + 3 * (p + 1) := by
    dsimp [a]
    have hj3 : j.val ≤ 3 := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (p + 1) hj3) _
  have htop : p^2 + 4 * (p + 1) = (p + 2)^2 := by ring1
  have hstrict : p^2 + 3 * (p + 1) < (p + 2)^2 := by
    calc
      p^2 + 3 * (p + 1) < p^2 + 4 * (p + 1) := by omega
      _ = (p + 2)^2 := htop
  have hgap' : p + 2 ≤ s - r := by omega
  have hgapSq : (p + 2)^2 ≤ (s - r)^2 :=
    Nat.pow_le_pow_left hgap' 2
  have hrSq : r < (s - r)^2 :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_trans hra haBound) hstrict) hgapSq
  exact ⟨j, r, s, hr, hs, hra, haBound, hstrict, hgap', hrSq, hbetween⟩

#print axioms brocardFailure_produces_long_gap

end BrocardStrengthening
