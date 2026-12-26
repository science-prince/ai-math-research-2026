import V856AngularG34

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3440N1041
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 82061, 82061, 95031], [0, 0, 455124, 242495, 186370, 0, 0, 0], [0, 455124, 0, 271276, 239596, 34299, 34299, 34299], [0, 242495, 271276, 0, 238736, 187693, 187693, 187693], [0, 186370, 239596, 238736, 0, 193604, 193604, 193604], [82061, 0, 34299, 187693, 193604, 0, 186103, 186103], [82061, 0, 34299, 187693, 193604, 186103, 0, 186103], [95031, 0, 34299, 187693, 193604, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1077, 1485, 2358, 2586, 3309, 3309, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2636, 2807, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG34.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG34.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2358, 2586, 3309, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2636, 2807, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2636 := (H 2).2
  have u3 : r 3 ≤ rad 2807 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2586 ≤ r 3 := (H 3).1
  have ell4 : rad 3309 ≤ r 4 := (H 4).1
  have ell5 : rad 3309 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3440 ≤ r 6 := (H 6).1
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
end Leaf3440N1041

namespace Leaf3440N1045
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 82061, 82061, 95031], [0, 0, 455124, 242495, 77749, 0, 0, 0], [0, 455124, 0, 271276, 193996, 34299, 34299, 34299], [0, 242495, 271276, 0, 225660, 187693, 187693, 187693], [0, 77749, 193996, 225660, 0, 194556, 194556, 194556], [82061, 0, 34299, 187693, 194556, 0, 186103, 186103], [82061, 0, 34299, 187693, 194556, 186103, 0, 186103], [95031, 0, 34299, 187693, 194556, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1077, 1485, 2358, 2807, 3309, 3309, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2636, 3028, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG34.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG34.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2358, 2807, 3309, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2636, 3028, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2636 := (H 2).2
  have u3 : r 3 ≤ rad 3028 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2807 ≤ r 3 := (H 3).1
  have ell4 : rad 3309 ≤ r 4 := (H 4).1
  have ell5 : rad 3309 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3440 ≤ r 6 := (H 6).1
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
end Leaf3440N1045

namespace Leaf3440N1049
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 82061, 82061, 95031], [0, 0, 455124, 177091, 177091, 0, 0, 0], [0, 455124, 0, 234752, 234752, 34299, 34299, 34299], [0, 177091, 234752, 0, 229749, 194324, 194324, 194324], [0, 177091, 234752, 229749, 0, 194324, 194324, 194324], [82061, 0, 34299, 194324, 194324, 0, 186103, 186103], [82061, 0, 34299, 194324, 194324, 186103, 0, 186103], [95031, 0, 34299, 194324, 194324, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1077, 1485, 2636, 2636, 3309, 3309, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2832, 2832, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG34.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG34.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2636, 2586, 3309, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2914, 2832, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2832 := (P.ru (by decide : (2:Fin 14) ≤ 3)).trans ((H 3).2)
  have u3 : r 3 ≤ rad 2832 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 2636 ≤ r 3 := ell2.trans (P.ru (by decide : (2:Fin 14) ≤ 3))
  have ell4 : rad 3309 ≤ r 4 := (H 4).1
  have ell5 : rad 3309 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3440 ≤ r 6 := (H 6).1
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
end Leaf3440N1049

namespace Leaf3440N1051
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 82061, 82061, 95031], [0, 0, 455124, 143304, 77749, 0, 0, 0], [0, 455124, 0, 218369, 193996, 34299, 34299, 34299], [0, 143304, 218369, 0, 218216, 194324, 194324, 194324], [0, 77749, 193996, 218216, 0, 194556, 194556, 194556], [82061, 0, 34299, 194324, 194556, 0, 186103, 186103], [82061, 0, 34299, 194324, 194556, 186103, 0, 186103], [95031, 0, 34299, 194324, 194556, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1077, 1485, 2636, 2832, 3309, 3309, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2914, 3028, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG34.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG34.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2636, 2832, 3309, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2914, 3028, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2914 := (H 2).2
  have u3 : r 3 ≤ rad 3028 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 2832 ≤ r 3 := (H 3).1
  have ell4 : rad 3309 ≤ r 4 := (H 4).1
  have ell5 : rad 3309 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3440 ≤ r 6 := (H 6).1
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
end Leaf3440N1051

namespace Leaf3440N1073
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 82061, 82061, 95031], [0, 0, 414435, 265577, 227847, 0, 0, 0], [0, 414435, 0, 268967, 234563, 0, 0, 0], [0, 265577, 268967, 0, 238736, 187693, 187693, 187693], [0, 227847, 234563, 238736, 0, 193604, 193604, 193604], [82061, 0, 0, 187693, 193604, 0, 186103, 186103], [82061, 0, 0, 187693, 193604, 186103, 0, 186103], [95031, 0, 0, 187693, 193604, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2358, 2586, 3309, 3309, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1650, 1650, 2636, 2807, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG34.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG34.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2358, 2586, 3309, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1650, 2636, 2807, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1650 := (P.ru (by decide : (0:Fin 14) ≤ 1)).trans ((H 1).2)
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2636 := (H 2).2
  have u3 : r 3 ≤ rad 2807 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2586 ≤ r 3 := (H 3).1
  have ell4 : rad 3309 ≤ r 4 := (H 4).1
  have ell5 : rad 3309 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
  have ell6 : rad 3440 ≤ r 6 := (H 6).1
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
end Leaf3440N1073

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3440N1041.terminal
#print axioms A023393LowCert14.Leaf3440N1045.terminal
#print axioms A023393LowCert14.Leaf3440N1049.terminal
#print axioms A023393LowCert14.Leaf3440N1051.terminal
#print axioms A023393LowCert14.Leaf3440N1073.terminal
