-- Concatenate this file after Proof.lean to verify the full target and its axioms.
#check @_root_.CollatzConjecture.collatz_conjecture

example {m n a b : ℕ} (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    (3 * m + 1 = 2 ^ a * n ∧ 3 * n + 1 = 2 ^ b * m) ↔
      m = 1 ∧ n = 1 ∧ a = 2 ∧ b = 2 :=
  @_root_.CollatzConjecture.TwoOddCycle.classification m n a b hm hn ha hb
#print axioms CollatzConjecture.TwoOddCycle.classification
