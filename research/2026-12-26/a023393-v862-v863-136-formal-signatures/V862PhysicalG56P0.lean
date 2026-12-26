import V862AngularG56

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3400N8715
def M : List (List Nat) := [[127851, 0, 0, 0, 51775, 51775, 78065, 91484], [0, 0, 455124, 291149, 0, 0, 0, 0], [0, 455124, 0, 294525, 144386, 144386, 59500, 59500], [0, 291149, 294525, 0, 211837, 211837, 190835, 190835], [51775, 0, 144386, 211837, 0, 200645, 192946, 192946], [51775, 0, 144386, 211837, 200645, 0, 192946, 192946], [78065, 0, 59500, 190835, 192946, 192946, 0, 187774], [91484, 0, 59500, 190835, 192946, 192946, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2358, 3119, 3119, 3276, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2493, 3226, 3226, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG56.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG56.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2358, 3119, 2828, 3276, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2493, 3226, 3226, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2493 := (H 2).2
  have u3 : r 3 ≤ rad 3226 := (H 3).2
  have u4 : r 4 ≤ rad 3226 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 3119 ≤ r 3 := (H 3).1
  have ell4 : rad 3119 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3276 ≤ r 5 := (H 5).1
  have ell6 : rad 3400 ≤ r 6 := (H 6).1
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 7 6 [6,5,4,3,2,1] l (by decide)
      ((by decide : (0::(7::List.replicate 6 0)++[6,5,4,3,2,1]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact ⟨ell2,u2⟩
    · exact ⟨ell3,u3⟩
    · exact ⟨ell4,u4⟩
    · exact ⟨ell5,u5⟩
    · exact ⟨ell6,u6⟩
    · exact H 7
    · exact H 8
    · exact H 9
    · exact H 10
    · exact H 11
    · exact H 12
    · exact H 13
end Leaf3400N8715

namespace Leaf3400N8719
def M : List (List Nat) := [[127851, 0, 0, 0, 51775, 51775, 78065, 91484], [0, 0, 455124, 258668, 0, 0, 0, 0], [0, 455124, 0, 272707, 144386, 144386, 59500, 59500], [0, 258668, 272707, 0, 212568, 212568, 194486, 194486], [51775, 0, 144386, 212568, 0, 200645, 192946, 192946], [51775, 0, 144386, 212568, 200645, 0, 192946, 192946], [78065, 0, 59500, 194486, 192946, 192946, 0, 187774], [91484, 0, 59500, 194486, 192946, 192946, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2493, 3119, 3119, 3276, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2628, 3226, 3226, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG56.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG56.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2493, 3119, 2828, 3276, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2628, 3226, 3226, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2628 := (H 2).2
  have u3 : r 3 ≤ rad 3226 := (H 3).2
  have u4 : r 4 ≤ rad 3226 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2493 ≤ r 2 := (H 2).1
  have ell3 : rad 3119 ≤ r 3 := (H 3).1
  have ell4 : rad 3119 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3276 ≤ r 5 := (H 5).1
  have ell6 : rad 3400 ≤ r 6 := (H 6).1
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 7 6 [6,5,4,3,2,1] l (by decide)
      ((by decide : (0::(7::List.replicate 6 0)++[6,5,4,3,2,1]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact ⟨ell2,u2⟩
    · exact ⟨ell3,u3⟩
    · exact ⟨ell4,u4⟩
    · exact ⟨ell5,u5⟩
    · exact ⟨ell6,u6⟩
    · exact H 7
    · exact H 8
    · exact H 9
    · exact H 10
    · exact H 11
    · exact H 12
    · exact H 13
end Leaf3400N8719

namespace Leaf3400N8843
def M : List (List Nat) := [[127851, 0, 0, 0, 51775, 51775, 78065, 91484], [0, 0, 455124, 223717, 0, 0, 0, 0], [0, 455124, 0, 247973, 144386, 144386, 59500, 59500], [0, 223717, 247973, 0, 211299, 211299, 196607, 196607], [51775, 0, 144386, 211299, 0, 200645, 192946, 192946], [51775, 0, 144386, 211299, 200645, 0, 192946, 192946], [78065, 0, 59500, 196607, 192946, 192946, 0, 187774], [91484, 0, 59500, 196607, 192946, 192946, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2628, 3119, 3119, 3276, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2763, 3226, 3226, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG56.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG56.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2628, 3119, 2828, 3276, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2763, 3226, 3226, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2763 := (H 2).2
  have u3 : r 3 ≤ rad 3226 := (H 3).2
  have u4 : r 4 ≤ rad 3226 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2628 ≤ r 2 := (H 2).1
  have ell3 : rad 3119 ≤ r 3 := (H 3).1
  have ell4 : rad 3119 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3276 ≤ r 5 := (H 5).1
  have ell6 : rad 3400 ≤ r 6 := (H 6).1
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 7 6 [6,5,4,3,2,1] l (by decide)
      ((by decide : (0::(7::List.replicate 6 0)++[6,5,4,3,2,1]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact ⟨ell2,u2⟩
    · exact ⟨ell3,u3⟩
    · exact ⟨ell4,u4⟩
    · exact ⟨ell5,u5⟩
    · exact ⟨ell6,u6⟩
    · exact H 7
    · exact H 8
    · exact H 9
    · exact H 10
    · exact H 11
    · exact H 12
    · exact H 13
end Leaf3400N8843

namespace Leaf3400N8847
def M : List (List Nat) := [[127851, 0, 0, 0, 51775, 51775, 78065, 91484], [0, 0, 455124, 184213, 0, 0, 0, 0], [0, 455124, 0, 221428, 144386, 144386, 59500, 59500], [0, 184213, 221428, 0, 209111, 209111, 197217, 197217], [51775, 0, 144386, 209111, 0, 200645, 192946, 192946], [51775, 0, 144386, 209111, 200645, 0, 192946, 192946], [78065, 0, 59500, 197217, 192946, 192946, 0, 187774], [91484, 0, 59500, 197217, 192946, 192946, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2763, 3119, 3119, 3276, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2899, 3226, 3226, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG56.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG56.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2763, 3119, 2828, 3276, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2899, 3226, 3226, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2899 := (H 2).2
  have u3 : r 3 ≤ rad 3226 := (H 3).2
  have u4 : r 4 ≤ rad 3226 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2763 ≤ r 2 := (H 2).1
  have ell3 : rad 3119 ≤ r 3 := (H 3).1
  have ell4 : rad 3119 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3276 ≤ r 5 := (H 5).1
  have ell6 : rad 3400 ≤ r 6 := (H 6).1
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 7 6 [6,5,4,3,2,1] l (by decide)
      ((by decide : (0::(7::List.replicate 6 0)++[6,5,4,3,2,1]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact ⟨ell2,u2⟩
    · exact ⟨ell3,u3⟩
    · exact ⟨ell4,u4⟩
    · exact ⟨ell5,u5⟩
    · exact ⟨ell6,u6⟩
    · exact H 7
    · exact H 8
    · exact H 9
    · exact H 10
    · exact H 11
    · exact H 12
    · exact H 13
end Leaf3400N8847

namespace Leaf3400N17937
def M : List (List Nat) := [[127851, 0, 0, 0, 51775, 51775, 78065, 91484], [0, 0, 459479, 295029, 101936, 101936, 0, 0], [0, 459479, 0, 296045, 127008, 127008, 0, 0], [0, 295029, 296045, 0, 211837, 211837, 190835, 190835], [51775, 101936, 127008, 211837, 0, 200645, 192946, 192946], [51775, 101936, 127008, 211837, 200645, 0, 192946, 192946], [78065, 0, 0, 190835, 192946, 192946, 0, 187774], [91484, 0, 0, 190835, 192946, 192946, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2358, 3119, 3119, 3276, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1532, 2493, 3226, 3226, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG56.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG56.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2358, 3119, 2828, 3276, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1532, 2493, 3226, 3226, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1494 := (H 0).2
  have u1 : r 1 ≤ rad 1532 := (H 1).2
  have u2 : r 2 ≤ rad 2493 := (H 2).2
  have u3 : r 3 ≤ rad 3226 := (H 3).2
  have u4 : r 4 ≤ rad 3226 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 3119 ≤ r 3 := (H 3).1
  have ell4 : rad 3119 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3276 ≤ r 5 := (H 5).1
  have ell6 : rad 3400 ≤ r 6 := (H 6).1
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 7 6 [6,5,4,3,2,1] l (by decide)
      ((by decide : (0::(7::List.replicate 6 0)++[6,5,4,3,2,1]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact ⟨ell2,u2⟩
    · exact ⟨ell3,u3⟩
    · exact ⟨ell4,u4⟩
    · exact ⟨ell5,u5⟩
    · exact ⟨ell6,u6⟩
    · exact H 7
    · exact H 8
    · exact H 9
    · exact H 10
    · exact H 11
    · exact H 12
    · exact H 13
end Leaf3400N17937

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3400N8715.terminal
#print axioms A023393LowCert14.Leaf3400N8719.terminal
#print axioms A023393LowCert14.Leaf3400N8843.terminal
#print axioms A023393LowCert14.Leaf3400N8847.terminal
#print axioms A023393LowCert14.Leaf3400N17937.terminal
