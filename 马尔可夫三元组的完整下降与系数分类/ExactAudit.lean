import OMAStatements.S_wp_uniqueness_conjecture_for_markov_numbers
import Proof

namespace MarkovHurwitz

/-- A type-only guard: this neither proves nor assumes the upstream conjecture. -/
theorem original_target_type_guard :
    (type_of% @_root_.OMA.S_wp_uniqueness_conjecture_for_markov_numbers.main) =
      (∀ a b c a' b' : ℕ,
        _root_.OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple a b c →
        _root_.OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple a' b' c →
        a = a' ∧ b = b') := rfl

/-- Exact expanded statement of the independent target, including every positivity hypothesis. -/
theorem expanded_generation (k x y z : ℤ) :
    (0 < k ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ x^2+y^2+z^2 = k*x*y*z) ↔
      _root_.MarkovHurwitz.Generated k x y z :=
  _root_.MarkovHurwitz.generation_iff

/-- Formal bridge to the original site's exact normalized predicate. -/
theorem normalized_generation (a b c : ℕ) :
    _root_.OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple a b c ↔
      a ≤ b ∧ b ≤ c ∧ _root_.MarkovHurwitz.Generated 3 (a : ℤ) (b : ℤ) (c : ℤ) := by
  constructor
  · rintro ⟨ha, hab, hbc, he⟩
    refine ⟨hab, hbc, solution_generated ?_⟩
    refine ⟨by norm_num, by exact_mod_cast ha,
      by exact_mod_cast (lt_of_lt_of_le ha hab),
      by exact_mod_cast (lt_of_lt_of_le ha (le_trans hab hbc)), ?_⟩
    exact_mod_cast he
  · rintro ⟨hab, hbc, hg⟩
    rcases generated_sound hg with ⟨_, ha, _, _, he⟩
    exact ⟨by exact_mod_cast ha, hab, hbc, by exact_mod_cast he⟩

end MarkovHurwitz

example : ∀ k : ℤ, (∃ x y z : ℤ,
    0 < k ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ x^2+y^2+z^2 = k*x*y*z) ↔ k = 1 ∨ k = 3 :=
  _root_.MarkovHurwitz.coefficient_classification

#print axioms MarkovHurwitz.Solution.vieta
#print axioms MarkovHurwitz.ordered_descent
#print axioms MarkovHurwitz.generation_iff
#print axioms MarkovHurwitz.coefficient_classification
#print axioms MarkovHurwitz.original_target_type_guard
#print axioms MarkovHurwitz.expanded_generation
#print axioms MarkovHurwitz.normalized_generation
