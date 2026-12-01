import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture

/-
Comparison baseline, Apache-2.0. The identity lemma, five class lemmas,
prime_outside_one_mod_sixty, and scale_decomposition are copied unchanged from
Krgrocon's merged R1 (PR #5503). They are not our contribution.
The adapter and final statements align it with exactly the new proof's goals.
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

lemma class_fifteen_eleven (k : ℕ) : HasSierpinskiDecomposition (15 * k + 11) := by
  let n := 15 * k + 11
  let a := 3 * (k + 1)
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

lemma prime_outside_one_mod_sixty (p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    (hnot : p % 60 ≠ 1) : HasSierpinskiDecomposition p := by
  have nonzero (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 5) : p % d ≠ 0 := by
    intro hdvd
    have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdvd)
    omega
  have classes : ∀ r : Fin 60, r.val % 2 = 0 ∨ r.val % 3 = 0 ∨ r.val % 5 = 0 ∨
      r.val = 1 ∨ r.val % 5 = 3 ∨ r.val % 5 = 4 ∨ r.val % 10 = 7 ∨
      r.val % 15 = 11 ∨ r.val % 20 = 11 := by decide
  have h := classes ⟨p % 60, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 60),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 60), Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 60),
    Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 60), Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 60),
    Nat.mod_mod_of_dvd _ (by decide : 20 ∣ 60)] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact (nonzero 2 (by decide) (by decide) h).elim
  · exact (nonzero 3 (by decide) (by decide) h).elim
  · exact (nonzero 5 (by decide) (by decide) h).elim
  · exact (hnot h).elim
  · convert class_five_three (p / 5) using 1
    omega
  · convert class_five_four (p / 5) using 1
    omega
  · convert class_ten_seven (p / 10) using 1
    omega
  · convert class_fifteen_eleven (p / 15) using 1
    omega
  · convert class_twenty_eleven (p / 20) using 1
    omega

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
  by_cases hsmall : p ≤ 5
  · have hp2 := hp.two_le
    interval_cases p
    · exact ⟨1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact class_five_three 0
    · norm_num at hp
    · exact ⟨2, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · apply prime_outside_one_mod_sixty p hp (by omega)
    intro h
    apply hmod
    have h20 := congrArg (fun n : ℕ => n % 20) h
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 20 ∣ 60), Nat.one_mod] using h20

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
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.class_fifteen_eleven
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.class_twenty_eleven
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.prime_outside_one_mod_sixty
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.scale_decomposition
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.of_dvd
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.prime_nonexceptional
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.counterexample_prime_factors
#print axioms SierpinskiEgyptianFractionConjecture.PrimeReduction.mod_twenty
