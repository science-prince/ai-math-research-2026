import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1
import Proof

/-! Original platform H1, restored as a corollary of the positive-coefficient theorem. -/
theorem OMA.solution : _root_.OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := by
  intro k m _hk hm hodd heq
  exact _root_.ErdosMoser.OddExponent.classification k m hodd hm heq

example : _root_.OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := _root_.OMA.solution
example : ∀ k m : ℕ, 0 < k → 0 < m → Odd k →
    _root_.ErdosMoser.powerSum k m = m ^ k → k = 1 ∧ m = 3 := _root_.OMA.solution

-- Inspect only the TYPE of the open parent, without using its proof value.
example : (type_of% @_root_.ErdosMoser.erdos_moser_conjecture) =
    (∀ k m : ℕ, 0 < k → 0 < m → _root_.ErdosMoser.powerSum k m = m ^ k →
      k = 1 ∧ m = 3) := rfl

-- Expanded independent root target, including all positivity hypotheses.
example : ∀ k m a : ℕ, Odd k → 0 < m → 0 < a →
    ((∑ i ∈ Finset.Ico 1 m, i ^ k) = a * m ^ k ↔ k = 1 ∧ m = 2 * a + 1) :=
  _root_.ErdosMoser.OddExponent.coefficient_classification_iff
example : ∀ k m a : ℕ, Odd k →
    (∑ i ∈ Finset.Ico 1 m, i ^ k) = a * m ^ k → m + 1 ∣ 2 * (a + 1) :=
  _root_.ErdosMoser.OddExponent.coefficient_divisor

#print axioms OMA.solution
#print axioms ErdosMoser.OddExponent.paired_sum
#print axioms ErdosMoser.OddExponent.coefficient_divisor
#print axioms ErdosMoser.OddExponent.twice_sum_lt
#print axioms ErdosMoser.OddExponent.coefficient_classification
#print axioms ErdosMoser.OddExponent.classification
#print axioms ErdosMoser.OddExponent.coefficient_classification_iff
