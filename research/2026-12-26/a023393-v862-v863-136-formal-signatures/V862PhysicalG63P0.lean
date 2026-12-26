import V862AngularG63

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3440N8835
def M : List (List Nat) := [[127851, 0, 0, 0, 55927, 55927, 55927, 95031], [0, 0, 455124, 220441, 0, 0, 0, 0], [0, 455124, 0, 245706, 137651, 137651, 124517, 34299], [0, 220441, 245706, 0, 209752, 209752, 207165, 194324], [55927, 0, 137651, 209752, 0, 199176, 197813, 191305], [55927, 0, 137651, 209752, 199176, 0, 197813, 191305], [55927, 0, 124517, 207165, 197813, 197813, 0, 190459], [95031, 0, 34299, 194324, 191305, 191305, 190459, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2636, 3138, 3138, 3138, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2775, 3249, 3249, 3291, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG63.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG63.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2636, 3138, 2828, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2775, 3249, 3249, 3291, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2775 := (H 2).2
  have u3 : r 3 ≤ rad 3249 := (H 3).2
  have u4 : r 4 ≤ rad 3249 := (H 4).2
  have u5 : r 5 ≤ rad 3291 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 3138 ≤ r 3 := (H 3).1
  have ell4 : rad 3138 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3138 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3440N8835

namespace Leaf3440N8839
def M : List (List Nat) := [[127851, 0, 0, 0, 55927, 55927, 55927, 95031], [0, 0, 455124, 179458, 0, 0, 0, 0], [0, 455124, 0, 218369, 137651, 137651, 124517, 34299], [0, 179458, 218369, 0, 207638, 207638, 205436, 195362], [55927, 0, 137651, 207638, 0, 199176, 197813, 191305], [55927, 0, 137651, 207638, 199176, 0, 197813, 191305], [55927, 0, 124517, 205436, 197813, 197813, 0, 190459], [95031, 0, 34299, 195362, 191305, 191305, 190459, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2775, 3138, 3138, 3138, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2914, 3249, 3249, 3291, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG63.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG63.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2775, 3138, 2828, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2914, 3249, 3249, 3291, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2914 := (H 2).2
  have u3 : r 3 ≤ rad 3249 := (H 3).2
  have u4 : r 4 ≤ rad 3249 := (H 4).2
  have u5 : r 5 ≤ rad 3291 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2775 ≤ r 2 := (H 2).1
  have ell3 : rad 3138 ≤ r 3 := (H 3).1
  have ell4 : rad 3138 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3138 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3440N8839

namespace Leaf3440N18177
def M : List (List Nat) := [[127851, 0, 0, 0, 55927, 55927, 55927, 95031], [0, 0, 459479, 235188, 90838, 90838, 66161, 0], [0, 459479, 0, 241223, 118822, 118822, 102337, 0], [0, 235188, 241223, 0, 209752, 209752, 207165, 194324], [55927, 90838, 118822, 209752, 0, 199176, 197813, 191305], [55927, 90838, 118822, 209752, 199176, 0, 197813, 191305], [55927, 66161, 102337, 207165, 197813, 197813, 0, 190459], [95031, 0, 0, 194324, 191305, 191305, 190459, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2636, 3138, 3138, 3138, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1532, 2775, 3249, 3249, 3291, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG63.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG63.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2636, 3138, 2828, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1532, 2775, 3249, 3249, 3291, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1494 := (H 0).2
  have u1 : r 1 ≤ rad 1532 := (H 1).2
  have u2 : r 2 ≤ rad 2775 := (H 2).2
  have u3 : r 3 ≤ rad 3249 := (H 3).2
  have u4 : r 4 ≤ rad 3249 := (H 4).2
  have u5 : r 5 ≤ rad 3291 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 3138 ≤ r 3 := (H 3).1
  have ell4 : rad 3138 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3138 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3440N18177

namespace Leaf3440N18181
def M : List (List Nat) := [[127851, 0, 0, 0, 55927, 55927, 55927, 95031], [0, 0, 459479, 202003, 90838, 90838, 66161, 0], [0, 459479, 0, 211301, 118822, 118822, 102337, 0], [0, 202003, 211301, 0, 207638, 207638, 205436, 195362], [55927, 90838, 118822, 207638, 0, 199176, 197813, 191305], [55927, 90838, 118822, 207638, 199176, 0, 197813, 191305], [55927, 66161, 102337, 205436, 197813, 197813, 0, 190459], [95031, 0, 0, 195362, 191305, 191305, 190459, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2775, 3138, 3138, 3138, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1532, 2914, 3249, 3249, 3291, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG63.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG63.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2775, 3138, 2828, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1532, 2914, 3249, 3249, 3291, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1494 := (H 0).2
  have u1 : r 1 ≤ rad 1532 := (H 1).2
  have u2 : r 2 ≤ rad 2914 := (H 2).2
  have u3 : r 3 ≤ rad 3249 := (H 3).2
  have u4 : r 4 ≤ rad 3249 := (H 4).2
  have u5 : r 5 ≤ rad 3291 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2775 ≤ r 2 := (H 2).1
  have ell3 : rad 3138 ≤ r 3 := (H 3).1
  have ell4 : rad 3138 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3138 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3440N18181

namespace Leaf3470N8835
def M : List (List Nat) := [[127851, 0, 0, 0, 59710, 59710, 59710, 97494], [0, 0, 455124, 217408, 0, 0, 0, 0], [0, 455124, 0, 243616, 130920, 130920, 119510, 0], [0, 217408, 243616, 0, 208287, 208287, 206136, 192021], [59710, 0, 130920, 208287, 0, 197791, 196676, 189708], [59710, 0, 130920, 208287, 197791, 0, 196676, 189708], [59710, 0, 119510, 206136, 196676, 196676, 0, 189035], [97494, 0, 0, 192021, 189708, 189708, 189035, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2643, 3157, 3157, 3157, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2786, 3271, 3271, 3306, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG63.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG63.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2643, 3157, 2828, 3113, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2786, 3271, 3271, 3306, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2786 := (H 2).2
  have u3 : r 3 ≤ rad 3271 := (H 3).2
  have u4 : r 4 ≤ rad 3271 := (H 4).2
  have u5 : r 5 ≤ rad 3306 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2643 ≤ r 2 := (H 2).1
  have ell3 : rad 3157 ≤ r 3 := (H 3).1
  have ell4 : rad 3157 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3157 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3470N8835

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3440N8835.terminal
#print axioms A023393LowCert14.Leaf3440N8839.terminal
#print axioms A023393LowCert14.Leaf3440N18177.terminal
#print axioms A023393LowCert14.Leaf3440N18181.terminal
#print axioms A023393LowCert14.Leaf3470N8835.terminal
