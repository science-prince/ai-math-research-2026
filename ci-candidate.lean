import OMAReductions.R_oeis_a109385_R1_H2_R1

/-!
A maximal symmetric truth profile cannot gain prime faces by editing one
vertex. Separate this local-stability case from the remaining binate
global knapsack of truth vertices. Earlier personal work on compatible
diamond orientations and fixed distinguished coordinate blocks is distinct.
-/
namespace OMA.R_oeis_a109385_R1_H2_R1_H2_R1
open OMA.S_oeis_a109385

/-- Uniform bound for truth sets agreeing off one vertex with any optimum
among the symmetric truth sets. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f g : TruthSet n) (z : Assignment n),
    symmetric g = true →
    primeCount g = ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount →
    (∀ x : Assignment n, x ≠ z → (x ∈ f ↔ x ∈ g)) →
    primeCount f ≤ ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount

/-- Unresolved genuinely asymmetric case outside every one-edit neighborhood
of a symmetric optimum. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f : TruthSet n), 3 ≤ n →
    (∀ i : Fin n, (∃ x : Assignment n, i ∉ x ∧ x ∈ f ∧ insert i x ∉ f) ∧
      (∃ x : Assignment n, i ∉ x ∧ x ∉ f ∧ insert i x ∈ f)) →
    symmetric f = false →
    (¬ ∃ (g : TruthSet n) (z : Assignment n), symmetric g = true ∧
      primeCount g = ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount ∧
      (∀ x : Assignment n, x ≠ z → (x ∈ f ↔ x ∈ g))) →
    primeCount f ≤ ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount

theorem main : H1 → H2 → OMA.R_oeis_a109385_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  intro n f hn hbin
  by_cases hs : symmetric f = true
  · exact Finset.le_sup (f := primeCount) (Finset.mem_filter.mpr
      ⟨OMA.R_oeis_a109385_R1.in_functions f, hs⟩)
  · by_cases hm : ∃ (g : TruthSet n) (z : Assignment n), symmetric g = true ∧
        primeCount g = ((functionsOn n).filter (fun t => symmetric t = true)).sup primeCount ∧
        (∀ x : Assignment n, x ≠ z → (x ∈ f ↔ x ∈ g))
    · obtain ⟨g,z,hg,ho,he⟩ := hm
      exact h1 n f g z hg ho he
    · exact h2 n f hn hbin (Bool.eq_false_iff.mpr hs) hm

end OMA.R_oeis_a109385_R1_H2_R1_H2_R1
