import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture

/-!
Corrected mod-20 comparison, Apache-2.0. Only the identity helper, four used
class lemmas, and scaling lemma are retained verbatim from Krgrocon's merged
R1 (PR #5503). No mod-60 theorem, mod-15 family, or mod-60 branch is included.
The prime classifier, divisor interface and final targets are identical to
the candidate after renaming the family/scaling calls. Not our contribution.
-/
namespace SierpinskiEgyptianFractionConjecture.PrimeReduction

lemma decomposition_of_identity {n x y z : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 5 * x * y * z = n * (y * z + x * z + x * y)) :
    HasSierpinskiDecomposition n := by
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  have hq : (5 : ℚ) * x * y * z =
      (n : ℚ) * ((y : ℚ) * z + (x : ℚ) * z + (x : ℚ) * y) := by
    exact_mod_cast h
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  field_simp [hn', hx', hy', hz']
  linear_combination hq

lemma class_five_three (k : ℕ) : HasSierpinskiDecomposition (5 * k + 3) := by
  let n := 5 * k + 3
  let a := k + 1
  apply decomposition_of_identity (x := a) (y := n * a) (z := n * a)
  all_goals try dsimp [n, a]
  all_goals first | positivity | ring

lemma class_five_four (k : ℕ) : HasSierpinskiDecomposition (5 * k + 4) := by
  let n := 5 * k + 4
  let a := k + 1
  apply decomposition_of_identity (x := a) (y := 2 * n * a) (z := 2 * n * a)
  all_goals try dsimp [n, a]
  all_goals first | positivity | ring

lemma class_ten_seven (k : ℕ) : HasSierpinskiDecomposition (10 * k + 7) := by
  let n := 10 * k + 7
  let a := 2 * (k + 1)
  apply decomposition_of_identity (x := a) (y := n * (k + 1)) (z := n * a)
  all_goals try dsimp [n, a]
  all_goals first | positivity | ring

lemma class_twenty_eleven (k : ℕ) : HasSierpinskiDecomposition (20 * k + 11) := by
  let n := 20 * k + 11
  let a := 4 * k + 3
  let b := k + 1
  apply decomposition_of_identity (x := a) (y := n * b) (z := n * a * b)
  all_goals try dsimp [n, a, b]
  all_goals first | positivity | ring

lemma scale_decomposition {p k : ℕ} (hk : 0 < k) (h : HasSierpinskiDecomposition p) :
    HasSierpinskiDecomposition (p * k) := by
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := h
  refine ⟨x * k, y * k, z * k, Nat.mul_pos hx hk, Nat.mul_pos hy hk,
    Nat.mul_pos hz hk, ?_⟩
  simp only [Nat.cast_mul, ← div_div, ← add_div, he]

theorem of_dvd {d n : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (h : HasSierpinskiDecomposition d) : HasSierpinskiDecomposition n := by
  obtain ⟨k, rfl⟩ := hd
  exact scale_decomposition (Nat.pos_of_mul_pos_left hn) h

theorem prime_nonexceptional {p : ℕ} (hp : p.Prime) (hmod : p % 20 ≠ 1) :
    HasSierpinskiDecomposition p := by
  by_cases h2 : p = 2
  · subst p
    exact ⟨1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  by_cases h5 : p = 5
  · subst p
    exact ⟨2, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hodd : p % 2 = 1 := hp.mod_two_eq_one_iff_ne_two.mpr h2
  have hfive : p % 5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have := (Nat.dvd_prime hp).mp hd
    omega
  have htwo20 : p % 20 % 2 = 1 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 20)] using hodd
  have hfive20 : p % 20 % 5 ≠ 0 := by
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 20)] using hfive
  have residues : p % 5 = 3 ∨ p % 5 = 4 ∨ p % 10 = 7 ∨ p % 20 = 11 := by
    have table : ∀ r : Fin 20, r.val % 2 = 1 → r.val % 5 ≠ 0 → r.val ≠ 1 →
        r.val % 5 = 3 ∨ r.val % 5 = 4 ∨ r.val % 10 = 7 ∨ r.val = 11 := by decide
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 20),
      Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 20)] using
      table ⟨p % 20, Nat.mod_lt _ (by decide)⟩ htwo20 hfive20 hmod
  rcases residues with h | h | h | h
  · have he : p = 5 * (p / 5) + 3 := by omega
    rw [he]
    exact class_five_three _
  · have he : p = 5 * (p / 5) + 4 := by omega
    rw [he]
    exact class_five_four _
  · have he : p = 10 * (p / 10) + 7 := by omega
    rw [he]
    exact class_ten_seven _
  · have he : p = 20 * (p / 20) + 11 := by omega
    rw [he]
    exact class_twenty_eleven _

/-- Every prime divisor of a counterexample lies in the sole exceptional class. -/
theorem counterexample_prime_factors {n : ℕ} (hn : 2 ≤ n)
    (hbad : ¬ HasSierpinskiDecomposition n) :
    ∀ p : ℕ, p.Prime → p ∣ n → p % 20 = 1 := by
  intro p hp hpd
  by_contra hmod
  exact hbad (of_dvd (by omega) hpd (prime_nonexceptional hp hmod))

/-- The whole conjecture is equivalent to its restriction to primes 1 modulo 20. -/
theorem mod_twenty :
    (∀ n : ℕ, 2 ≤ n → HasSierpinskiDecomposition n) ↔
    (∀ p : ℕ, p.Prime → p % 20 = 1 → HasSierpinskiDecomposition p) := by
  constructor
  · intro h p hp _
    exact h p hp.two_le
  · intro h n hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    apply of_dvd (by omega) hpd
    by_cases hmod : p % 20 = 1
    · exact h p hp hmod
    · exact prime_nonexceptional hp hmod

end SierpinskiEgyptianFractionConjecture.PrimeReduction

example :
    (type_of% @_root_.SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture) ↔
    (∀ p : ℕ, p.Prime → p % 20 = 1 →
      _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition p) := by
  constructor
  · intro h p hp _
    exact h hp.two_le
  · intro h n hn
    exact _root_.SierpinskiEgyptianFractionConjecture.PrimeReduction.mod_twenty.mpr h n hn
example :
    (∀ n : ℕ, 2 ≤ n → _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition n) ↔
    (∀ p : ℕ, p.Prime → p % 20 = 1 →
      _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition p) :=
  _root_.SierpinskiEgyptianFractionConjecture.PrimeReduction.mod_twenty
example {n : ℕ} (hn : 2 ≤ n)
    (hbad : ¬ _root_.SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition n) :
    ∀ p : ℕ, p.Prime → p ∣ n → p % 20 = 1 :=
  _root_.SierpinskiEgyptianFractionConjecture.PrimeReduction.counterexample_prime_factors hn hbad
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.decomposition_of_identity
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.class_five_three
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.class_five_four
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.class_ten_seven
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.class_twenty_eleven
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.scale_decomposition
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.of_dvd
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.prime_nonexceptional
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.counterexample_prime_factors
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.mod_twenty
