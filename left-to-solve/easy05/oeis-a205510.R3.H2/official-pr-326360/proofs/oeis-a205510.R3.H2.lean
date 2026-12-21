import OMAReductions.R_oeis_a205510_R3

/-!
# Proof of oeis-a205510.R3.H2

Proves that if bit `k` of `p` is `0` (`(p / 2^k) % 2 = 0`), then
`binaryHammingDistance p (p + 2^k) = 1`.
-/

namespace OMA.P_oeis_a205510_R3_H2

open OMA.S_oeis_a205510

private lemma digits_two_pow_sum (k : ℕ) : (Nat.digits 2 (2 ^ k)).sum = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < 2 * 2 ^ k := Nat.mul_pos (by decide) (Nat.two_pow_pos k)
    rw [pow_succ', Nat.digits_def' (by omega) hpos]
    have hmod : (2 * 2 ^ k) % 2 = 0 := by omega
    have hdiv : (2 * 2 ^ k) / 2 = 2 ^ k := by omega
    rw [hmod, hdiv, List.sum_cons, Nat.zero_add, ih]

private lemma xor_add_two_pow (p k : ℕ) (hbit : (p / 2 ^ k) % 2 = 0) :
    p ^^^ (p + 2 ^ k) = 2 ^ k := by
  induction k generalizing p with
  | zero =>
    have hmod : p % 2 = 0 := by simpa using hbit
    rw [pow_zero]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have h1 : (p + 1) % 2 = 1 := by omega
      have hp0 : p.testBit 0 = false := by
        simp only [Nat.testBit_zero, hmod]
        decide
      have hp1 : (p + 1).testBit 0 = true := by
        simp only [Nat.testBit_zero, h1, decide_true]
      rw [Nat.testBit_xor, hp0, hp1]
      rfl
    | succ i =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (p + 1) / 2 = p / 2 := by omega
      rw [hdiv]
      simp
  | succ k ih =>
    have hbit' : ((p / 2) / 2 ^ k) % 2 = 0 := by
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    have hsub := ih (p / 2) hbit'
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hpar : (p + 2 ^ (k + 1)) % 2 = p % 2 := by rw [pow_succ']; omega
      rw [Nat.testBit_xor, Nat.testBit_zero p,
        Nat.testBit_zero (p + 2 ^ (k + 1)), hpar, Bool.xor_self,
        Nat.testBit_two_pow]
      simp
    | succ i =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv_add : (p + 2 ^ (k + 1)) / 2 = p / 2 + 2 ^ k := by
        rw [pow_succ']; omega
      rw [hdiv_add, ← Nat.testBit_xor, hsub]
      rw [Nat.testBit_two_pow, Nat.testBit_two_pow]
      simp

lemma solution_aux : OMA.R_oeis_a205510_R3.H2 := by
  intro p k hbit
  unfold binaryHammingDistance
  rw [xor_add_two_pow p k hbit]
  exact digits_two_pow_sum k

end OMA.P_oeis_a205510_R3_H2

theorem OMA.solution : OMA.R_oeis_a205510_R3.H2 :=
  OMA.P_oeis_a205510_R3_H2.solution_aux
