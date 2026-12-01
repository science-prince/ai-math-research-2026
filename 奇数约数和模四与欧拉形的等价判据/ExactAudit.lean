import Proof

/-! Expanded root guards. The original open conjecture is checked only for its type. -/
open scoped ArithmeticFunction.sigma

-- Check the imported original conjecture's type without calling the conjecture.
example : (type_of% @_root_.PerfectNumbers.odd_perfect_number_conjecture) =
    (∀ n : ℕ, Nat.Perfect n → Even n) := rfl

-- EulerShape must include primality, both congruences, nondivisibility and the equation.
example (n : ℕ) : _root_.PerfectNumbers.EulerSigma.EulerShape n ↔
    ∃ p m a : ℕ, Nat.Prime p ∧ p % 4 = 1 ∧ a % 4 = 1 ∧
      ¬p ∣ m ∧ n = p ^ a * m ^ 2 := Iff.rfl

example (n : ℕ) (hn : Odd n) :
    (∑ d ∈ Nat.divisors n, d) % 4 = 2 ↔
      ∃ p m a : ℕ, Nat.Prime p ∧ p % 4 = 1 ∧ a % 4 = 1 ∧
        ¬p ∣ m ∧ n = p ^ a * m ^ 2 := by
  simpa only [ArithmeticFunction.sigma_one_apply,
    _root_.PerfectNumbers.EulerSigma.EulerShape] using
      _root_.PerfectNumbers.EulerSigma.sigma_mod_four_iff n hn

example (n : ℕ) (hn : Odd n) :
    Odd (∑ d ∈ Nat.divisors n, d) ↔ ∃ m : ℕ, n = m ^ 2 := by
  simpa only [ArithmeticFunction.sigma_one_apply] using
    _root_.PerfectNumbers.EulerSigma.sigma_odd_iff_square n hn

example : type_of% @_root_.PerfectNumbers.odd_perfect_number.euler_form :=
  _root_.PerfectNumbers.EulerSigma.original_euler_form

-- Fully expanded exact statement, also guarding the imported integer congruences.
example (n : ℕ) (hn : Odd n) (hp : Nat.Perfect n) :
    ∃ p m a : ℕ, Nat.Prime p ∧ (p : ℤ) ≡ 1 [ZMOD 4] ∧
      (a : ℤ) ≡ 1 [ZMOD 4] ∧ ¬p ∣ m ∧ n = p ^ a * m ^ 2 :=
  _root_.PerfectNumbers.EulerSigma.original_euler_form n hn hp

#print axioms _root_.PerfectNumbers.EulerSigma.EulerShape
#print axioms _root_.PerfectNumbers.EulerSigma.sigma_mod_four_iff
#print axioms _root_.PerfectNumbers.EulerSigma.sigma_odd_iff_square
#print axioms _root_.PerfectNumbers.EulerSigma.sigma_square_odd
#print axioms _root_.PerfectNumbers.EulerSigma.original_euler_form
