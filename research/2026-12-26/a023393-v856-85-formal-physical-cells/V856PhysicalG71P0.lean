import V856AngularG71

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3400N1051
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 79437, 79437, 91484], [0, 0, 455124, 149967, 88976, 0, 0, 0], [0, 455124, 0, 221428, 197332, 59500, 59500, 59500], [0, 149967, 221428, 0, 219370, 196607, 196607, 196607], [0, 88976, 197332, 219370, 0, 196278, 196278, 196278], [79437, 0, 59500, 196607, 196278, 0, 187774, 187774], [79437, 0, 59500, 196607, 196278, 187774, 0, 187774], [91484, 0, 59500, 196607, 196278, 187774, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1077, 1485, 2628, 2820, 3287, 3287, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2899, 3013, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG71.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG71.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2628, 2820, 3287, 3113, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2899, 3013, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2899 := (H 2).2
  have u3 : r 3 ≤ rad 3013 := (H 3).2
  have u4 : r 4 ≤ rad 3440 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2628 ≤ r 2 := (H 2).1
  have ell3 : rad 2820 ≤ r 3 := (H 3).1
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
end Leaf3400N1051

namespace Leaf3360N4439
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 80768, 80768, 87597], [0, 0, 455124, 190405, 35457, 0, 0, 0], [0, 455124, 0, 225462, 152775, 81945, 81945, 81945], [0, 190405, 225462, 0, 211064, 199713, 199713, 199713], [0, 35457, 152775, 211064, 0, 195159, 195159, 195159], [80768, 0, 81945, 199713, 195159, 0, 190051, 190051], [80768, 0, 81945, 199713, 195159, 190051, 0, 190051], [87597, 0, 81945, 199713, 195159, 190051, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2748, 2993, 3298, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2879, 3196, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG71.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG71.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2748, 2993, 3298, 3113, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2879, 3196, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2879 := (H 2).2
  have u3 : r 3 ≤ rad 3196 := (H 3).2
  have u4 : r 4 ≤ rad 3400 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2748 ≤ r 2 := (H 2).1
  have ell3 : rad 2993 ≤ r 3 := (H 3).1
  have ell4 : rad 3298 ≤ r 4 := (H 4).1
  have ell5 : rad 3298 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3360N4439

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3400N1051.terminal
#print axioms A023393LowCert14.Leaf3360N4439.terminal
