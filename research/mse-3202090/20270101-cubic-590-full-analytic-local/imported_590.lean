import Cubic590FullAnalytic

theorem imported_lowered_cutoff (p q m : Nat)
    (hp : p.Prime) (hq : q.Prime) (oq : Odd q) (qp : q<p)
    (hm : 14≤m) (even : m%2=0) (eqn : p^3=q^m+(p-q)) :
    q<590^3 := by
  exact Cubic590FullAnalytic.q_upper_even_590 p q m hp hq oq qp hm even eqn

theorem exact_590_grid_length (j : Nat) :
    25+24*j<205379000 ↔ j<8557458 := by omega

#print axioms imported_lowered_cutoff
#print axioms exact_590_grid_length
