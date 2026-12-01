import Candidate

example : _root_.OMA.R_Brocard_brocard_conjecture_R2.H1 := _root_.OMA.solution

example (n : ℕ) (h : 1 ≤ n) (hn : n < 40) :
    type_of% (@_root_.Brocard.brocard_conjecture n h) :=
  _root_.OMA.solution n h hn

#print axioms OMA.solution
