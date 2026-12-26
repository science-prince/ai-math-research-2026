import V862AngularG54

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3360N1051
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 75591, 75591, 87597], [0, 0, 455124, 158472, 102120, 0, 0, 0], [0, 455124, 0, 225462, 201714, 81945, 81945, 81945], [0, 158472, 225462, 0, 220927, 199650, 199650, 199650], [0, 102120, 201714, 220927, 0, 198595, 198595, 198595], [75591, 0, 81945, 199650, 198595, 0, 190051, 190051], [75591, 0, 81945, 199650, 198595, 190051, 0, 190051], [87597, 0, 81945, 199650, 198595, 190051, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1077, 1485, 2618, 2805, 3257, 3257, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2879, 2993, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG54.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG54.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2618, 2805, 3257, 3113, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2879, 2993, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2879 := (H 2).2
  have u3 : r 3 ≤ rad 2993 := (H 3).2
  have u4 : r 4 ≤ rad 3400 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2618 ≤ r 2 := (H 2).1
  have ell3 : rad 2805 ≤ r 3 := (H 3).1
  have ell4 : rad 3257 ≤ r 4 := (H 4).1
  have ell5 : rad 3257 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3360 ≤ r 6 := (H 6).1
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
end Leaf3360N1051

namespace Leaf3330N9105
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 76387, 76387, 84427], [0, 0, 459479, 244607, 126626, 0, 0, 0], [0, 459479, 0, 249793, 146407, 67537, 67537, 67537], [0, 244607, 249793, 0, 215375, 202683, 202683, 202683], [0, 126626, 146407, 215375, 0, 197417, 197417, 197417], [76387, 0, 67537, 202683, 197417, 0, 192384, 192384], [76387, 0, 67537, 202683, 197417, 192384, 0, 192384], [84427, 0, 67537, 202683, 197417, 192384, 192384, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2608, 2973, 3263, 3263, 3330, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1532, 2733, 3166, 3360, 3360, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG54.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG54.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2608, 2973, 3263, 3113, 3330, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1532, 2733, 3166, 3360, 3360, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1494 := (H 0).2
  have u1 : r 1 ≤ rad 1532 := (H 1).2
  have u2 : r 2 ≤ rad 2733 := (H 2).2
  have u3 : r 3 ≤ rad 3166 := (H 3).2
  have u4 : r 4 ≤ rad 3360 := (H 4).2
  have u5 : r 5 ≤ rad 3360 := (H 5).2
  have u6 : r 6 ≤ rad 3360 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2608 ≤ r 2 := (H 2).1
  have ell3 : rad 2973 ≤ r 3 := (H 3).1
  have ell4 : rad 3263 ≤ r 4 := (H 4).1
  have ell5 : rad 3263 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3330 ≤ r 6 := (H 6).1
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
end Leaf3330N9105

namespace Leaf3330N8861
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 76387, 76387, 84427], [0, 0, 476900, 198378, 74276, 0, 0, 0], [0, 476900, 0, 229446, 160781, 99581, 99581, 99581], [0, 198378, 229446, 0, 213047, 202236, 202236, 202236], [0, 74276, 160781, 213047, 0, 197417, 197417, 197417], [76387, 0, 99581, 202236, 197417, 0, 192384, 192384], [76387, 0, 99581, 202236, 197417, 192384, 0, 192384], [84427, 0, 99581, 202236, 197417, 192384, 192384, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1219, 1485, 2733, 2973, 3263, 3263, 3330, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1585, 2859, 3166, 3360, 3360, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG54.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG54.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2733, 2973, 3263, 3113, 3330, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1585, 2859, 3166, 3360, 3360, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1585 := (H 1).2
  have u2 : r 2 ≤ rad 2859 := (H 2).2
  have u3 : r 3 ≤ rad 3166 := (H 3).2
  have u4 : r 4 ≤ rad 3360 := (H 4).2
  have u5 : r 5 ≤ rad 3360 := (H 5).2
  have u6 : r 6 ≤ rad 3360 := (H 6).2
  have ell0 : rad 1219 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2733 ≤ r 2 := (H 2).1
  have ell3 : rad 2973 ≤ r 3 := (H 3).1
  have ell4 : rad 3263 ≤ r 4 := (H 4).1
  have ell5 : rad 3263 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3330 ≤ r 6 := (H 6).1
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
end Leaf3330N8861

namespace Leaf3360N2149
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 75591, 75591, 87597], [0, 0, 437879, 269368, 181221, 0, 0, 0], [0, 437879, 0, 272444, 192866, 34310, 34310, 34310], [0, 269368, 272444, 0, 228251, 194943, 194943, 194943], [0, 181221, 192866, 228251, 0, 198595, 198595, 198595], [75591, 0, 34310, 194943, 198595, 0, 190051, 190051], [75591, 0, 34310, 194943, 198595, 190051, 0, 190051], [87597, 0, 34310, 194943, 198595, 190051, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2358, 2789, 3257, 3257, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1650, 2618, 2993, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG54.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG54.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2358, 2789, 3257, 3113, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1650, 2618, 2993, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1494 := (H 0).2
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2618 := (H 2).2
  have u3 : r 3 ≤ rad 2993 := (H 3).2
  have u4 : r 4 ≤ rad 3400 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2789 ≤ r 3 := (H 3).1
  have ell4 : rad 3257 ≤ r 4 := (H 4).1
  have ell5 : rad 3257 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3360 ≤ r 6 := (H 6).1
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
end Leaf3360N2149

namespace Leaf3330N8977
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 76387, 76387, 84427], [0, 0, 459479, 297040, 126626, 0, 0, 0], [0, 459479, 0, 297895, 146407, 67537, 67537, 67537], [0, 297040, 297895, 0, 217333, 198962, 198962, 198962], [0, 126626, 146407, 217333, 0, 197417, 197417, 197417], [76387, 0, 67537, 198962, 197417, 0, 192384, 192384], [76387, 0, 67537, 198962, 197417, 192384, 0, 192384], [84427, 0, 67537, 198962, 197417, 192384, 192384, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2358, 2973, 3263, 3263, 3330, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1532, 2483, 3166, 3360, 3360, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG54.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG54.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2358, 2973, 3263, 3113, 3330, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1532, 2483, 3166, 3360, 3360, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1494 := (H 0).2
  have u1 : r 1 ≤ rad 1532 := (H 1).2
  have u2 : r 2 ≤ rad 2483 := (H 2).2
  have u3 : r 3 ≤ rad 3166 := (H 3).2
  have u4 : r 4 ≤ rad 3360 := (H 4).2
  have u5 : r 5 ≤ rad 3360 := (H 5).2
  have u6 : r 6 ≤ rad 3360 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2973 ≤ r 3 := (H 3).1
  have ell4 : rad 3263 ≤ r 4 := (H 4).1
  have ell5 : rad 3263 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3330 ≤ r 6 := (H 6).1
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
end Leaf3330N8977

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3360N1051.terminal
#print axioms A023393LowCert14.Leaf3330N9105.terminal
#print axioms A023393LowCert14.Leaf3330N8861.terminal
#print axioms A023393LowCert14.Leaf3360N2149.terminal
#print axioms A023393LowCert14.Leaf3330N8977.terminal
