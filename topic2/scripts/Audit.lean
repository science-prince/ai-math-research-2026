import Erdos292Doubling

example : ∀ n ∈ _root_.Erdos292.A, 1 < n → 2 * n ∈ _root_.Erdos292.A :=
  _root_.OMA.solution

#print axioms OMA.solution
