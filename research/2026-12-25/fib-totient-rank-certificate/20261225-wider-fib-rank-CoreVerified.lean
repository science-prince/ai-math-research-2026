import Init.Data.Nat.Gcd
import Init.Data.Nat.Lemmas

namespace WiderRankCore

/-- An index selected by its absence at all proper divisors is a full rank. -/
theorem rank_of_proper_divisors
    (f : Nat → Nat)
    (hfg : ∀ a b, f (Nat.gcd a b) = Nat.gcd (f a) (f b))
    {p r : Nat} (hr : 0 < r)
    (h1 : p ∣ f r)
    (h0 : ∀ d, d ∣ r → d < r → ¬ p ∣ f d)
    (n : Nat) : p ∣ f n ↔ r ∣ n := by
  constructor
  · intro hn
    have hp : p ∣ f (Nat.gcd r n) := by
      rw [hfg]
      exact Nat.dvd_gcd h1 hn
    apply Nat.gcd_eq_left_iff_dvd.mp
    by_cases h : Nat.gcd r n = r
    · exact h
    · have hl : Nat.gcd r n < r := Nat.lt_of_le_of_ne (Nat.gcd_le_left n hr) h
      exact False.elim (h0 _ (Nat.gcd_dvd_left r n) hl hp)
  · intro hn
    have hg : Nat.gcd (f r) (f n) = f r := by
      rw [← hfg, Nat.gcd_eq_left hn]
    exact Nat.dvd_trans h1 (Nat.gcd_eq_left_iff_dvd.mp hg)

/-- A small set of atomic deleted factors controls every proper divisor. -/
theorem rank_of_factor_deletions
    (f : Nat → Nat) (Atom : Nat → Prop)
    (hfg : ∀ a b, f (Nat.gcd a b) = Nat.gcd (f a) (f b))
    (ha : ∀ m, m ≠ 1 → ∃ q, Atom q ∧ q ∣ m)
    {p r : Nat} (hr : 0 < r) (h1 : p ∣ f r)
    (hm : ∀ q, Atom q → q ∣ r → ¬ p ∣ f (r / q))
    (n : Nat) : p ∣ f n ↔ r ∣ n := by
  apply rank_of_proper_divisors f hfg hr h1 _ n
  intro d hd hlt hp
  obtain ⟨a, e⟩ := hd
  have ha1 : a ≠ 1 := by
    intro h
    exact (Nat.ne_of_lt hlt) (by simpa only [h, Nat.mul_one] using e.symm)
  obtain ⟨q, hq, hqa⟩ := ha a ha1
  have hmul : d * q ∣ r := by
    rw [e]
    exact Nat.mul_dvd_mul_left d hqa
  have hqr : q ∣ r := Nat.dvd_trans (Nat.dvd_mul_left q d) hmul
  have hdq : d ∣ r / q :=
    (Nat.dvd_div_iff_mul_dvd hqr).2 (by simpa only [Nat.mul_comm] using hmul)
  have hfd : f d ∣ f (r / q) := by
    apply Nat.gcd_eq_left_iff_dvd.mp
    rw [← hfg, Nat.gcd_eq_left hdq]
  exact hm q hq hqr (Nat.dvd_trans hp hfd)

#print axioms rank_of_proper_divisors
#print axioms rank_of_factor_deletions

end WiderRankCore
