import V856AngularG6

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3470N573
def M : List (List Nat) := [[127851, 0, 0, 0, 28135, 77427, 77427, 97494], [0, 0, 377550, 198187, 78848, 0, 0, 0], [0, 377550, 0, 227438, 162260, 101082, 101082, 101082], [0, 198187, 227438, 0, 206232, 192021, 192021, 192021], [28135, 78848, 162260, 206232, 0, 189708, 189708, 189708], [77427, 0, 101082, 192021, 189708, 0, 184461, 184461], [77427, 0, 101082, 192021, 189708, 184461, 0, 184461], [97494, 0, 101082, 192021, 189708, 184461, 184461, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1650, 2643, 3043, 3271, 3271, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2929, 3271, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG6.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG6.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1650, 2643, 3043, 3271, 3113, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2929, 3271, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1679 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 2929 := (H 2).2
  have u3 : r 3 ≤ rad 3271 := (H 3).2
  have u4 : r 4 ≤ rad 3500 := (H 4).2
  have u5 : r 5 ≤ rad 3500 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1650 ≤ r 1 := (H 1).1
  have ell2 : rad 2643 ≤ r 2 := (H 2).1
  have ell3 : rad 3043 ≤ r 3 := (H 3).1
  have ell4 : rad 3271 ≤ r 4 := (H 4).1
  have ell5 : rad 3271 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3470 ≤ r 6 := (H 6).1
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
end Leaf3470N573

namespace Leaf3400N2149
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 79437, 79437, 91484], [0, 0, 437879, 267265, 175656, 0, 0, 0], [0, 437879, 0, 270515, 187982, 0, 0, 0], [0, 267265, 270515, 0, 226772, 190835, 190835, 190835], [0, 175656, 187982, 226772, 0, 196278, 196278, 196278], [79437, 0, 0, 190835, 196278, 0, 187774, 187774], [79437, 0, 0, 190835, 196278, 187774, 0, 187774], [91484, 0, 0, 190835, 196278, 187774, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2358, 2799, 3287, 3287, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1650, 2628, 3013, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG6.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG6.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2358, 2799, 3287, 3113, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1650, 2628, 3013, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1494 := (H 0).2
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2628 := (H 2).2
  have u3 : r 3 ≤ rad 3013 := (H 3).2
  have u4 : r 4 ≤ rad 3440 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2799 ≤ r 3 := (H 3).1
  have ell4 : rad 3287 ≤ r 4 := (H 4).1
  have ell5 : rad 3287 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3400N2149

namespace Leaf3470N15
def M : List (List Nat) := [[127851, 0, 0, 0, 77427, 77427, 77427, 97494], [0, 0, 278807, 109127, 109127, 109127, 109127, 109127], [0, 278807, 0, 109127, 109127, 109127, 109127, 109127], [0, 109127, 109127, 0, 184461, 184461, 184461, 184461], [77427, 109127, 109127, 184461, 0, 184461, 184461, 184461], [77427, 109127, 109127, 184461, 184461, 0, 184461, 184461], [77427, 109127, 109127, 184461, 184461, 184461, 0, 184461], [97494, 109127, 109127, 184461, 184461, 184461, 184461, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1679, 1679, 2358, 3271, 3271, 3271, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [2358, 2358, 3500, 3500, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG6.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG6.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1679, 1414, 2358, 3271, 2828, 3113, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [2358, 2358, 3500, 3500, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 2358 := (H 0).2
  have u1 : r 1 ≤ rad 2358 := (H 1).2
  have u2 : r 2 ≤ rad 3500 := (H 2).2
  have u3 : r 3 ≤ rad 3500 := (H 3).2
  have u4 : r 4 ≤ rad 3500 := (H 4).2
  have u5 : r 5 ≤ rad 3500 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1679 ≤ r 0 := (H 0).1
  have ell1 : rad 1679 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 14) ≤ 1))
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 3271 ≤ r 3 := (H 3).1
  have ell4 : rad 3271 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3271 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3470 ≤ r 6 := (H 6).1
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
end Leaf3470N15

namespace Leaf3400N1045
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 79437, 79437, 91484], [0, 0, 455124, 244901, 88976, 0, 0, 0], [0, 455124, 0, 272707, 197332, 59500, 59500, 59500], [0, 244901, 272707, 0, 226772, 190835, 190835, 190835], [0, 88976, 197332, 226772, 0, 196278, 196278, 196278], [79437, 0, 59500, 190835, 196278, 0, 187774, 187774], [79437, 0, 59500, 190835, 196278, 187774, 0, 187774], [91484, 0, 59500, 190835, 196278, 187774, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1077, 1485, 2358, 2799, 3287, 3287, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2628, 3013, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG6.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG6.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2358, 2799, 3287, 3113, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2628, 3013, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2628 := (H 2).2
  have u3 : r 3 ≤ rad 3013 := (H 3).2
  have u4 : r 4 ≤ rad 3440 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2799 ≤ r 3 := (H 3).1
  have ell4 : rad 3287 ≤ r 4 := (H 4).1
  have ell5 : rad 3287 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3400N1045

namespace Leaf3400N2145
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 79437, 79437, 91484], [0, 0, 437879, 267265, 229697, 0, 0, 0], [0, 437879, 0, 270515, 236239, 0, 0, 0], [0, 267265, 270515, 0, 239475, 190835, 190835, 190835], [0, 229697, 236239, 239475, 0, 196094, 196094, 196094], [79437, 0, 0, 190835, 196094, 0, 187774, 187774], [79437, 0, 0, 190835, 196094, 187774, 0, 187774], [91484, 0, 0, 190835, 196094, 187774, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2358, 2586, 3287, 3287, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1650, 2628, 2799, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG6.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG6.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2358, 2586, 3287, 3113, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1650, 2628, 2799, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1494 := (H 0).2
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2628 := (H 2).2
  have u3 : r 3 ≤ rad 2799 := (H 3).2
  have u4 : r 4 ≤ rad 3440 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2586 ≤ r 3 := (H 3).1
  have ell4 : rad 3287 ≤ r 4 := (H 4).1
  have ell5 : rad 3287 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3400N2145

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3470N573.terminal
#print axioms A023393LowCert14.Leaf3400N2149.terminal
#print axioms A023393LowCert14.Leaf3470N15.terminal
#print axioms A023393LowCert14.Leaf3400N1045.terminal
#print axioms A023393LowCert14.Leaf3400N2145.terminal
