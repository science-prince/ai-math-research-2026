import Proof

example : _root_.OMA.R_oeis_a001566_R1.H2 := _root_.OMA.solution
example : ∀ k : ℕ, 55 ∣ _root_.OMA.S_oeis_a001566.a (2 * k + 1) := _root_.OMA.solution
#print axioms OMA.solution
#print axioms A001566DivisibilityParity.term_residues
#print axioms A001566DivisibilityParity.quotient_residues
#print axioms A001566DivisibilityParity.divides_iff
