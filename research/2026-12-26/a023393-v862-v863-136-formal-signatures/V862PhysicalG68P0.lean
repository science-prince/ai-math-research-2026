import V862AngularG68

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3360N8749
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 66585, 80768, 87597], [0, 0, 455124, 261144, 35457, 0, 0, 0], [0, 455124, 0, 274490, 152775, 122204, 81945, 81945], [0, 261144, 274490, 0, 214743, 206819, 197978, 197978], [0, 35457, 152775, 214743, 0, 199060, 195159, 195159], [66585, 0, 122204, 206819, 199060, 0, 192800, 192800], [80768, 0, 81945, 197978, 195159, 192800, 0, 190051], [87597, 0, 81945, 197978, 195159, 192800, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2488, 2993, 3196, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2618, 3196, 3298, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG68.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG68.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2488, 2993, 3196, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2618, 3196, 3298, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2618 := (H 2).2
  have u3 : r 3 ≤ rad 3196 := (H 3).2
  have u4 : r 4 ≤ rad 3298 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2488 ≤ r 2 := (H 2).1
  have ell3 : rad 2993 ≤ r 3 := (H 3).1
  have ell4 : rad 3196 ≤ r 4 := (H 4).1
  have ell5 : rad 3298 ≤ r 5 := (H 5).1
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
end Leaf3360N8749

namespace Leaf3360N8873
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 66585, 80768, 87597], [0, 0, 455124, 227767, 35457, 0, 0, 0], [0, 455124, 0, 250789, 152775, 122204, 81945, 81945], [0, 227767, 250789, 0, 213327, 206940, 199650, 199650], [0, 35457, 152775, 213327, 0, 199060, 195159, 195159], [66585, 0, 122204, 206940, 199060, 0, 192800, 192800], [80768, 0, 81945, 199650, 195159, 192800, 0, 190051], [87597, 0, 81945, 199650, 195159, 192800, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2618, 2993, 3196, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2748, 3196, 3298, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG68.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG68.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2618, 2993, 3196, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2748, 3196, 3298, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2748 := (H 2).2
  have u3 : r 3 ≤ rad 3196 := (H 3).2
  have u4 : r 4 ≤ rad 3298 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2618 ≤ r 2 := (H 2).1
  have ell3 : rad 2993 ≤ r 3 := (H 3).1
  have ell4 : rad 3196 ≤ r 4 := (H 4).1
  have ell5 : rad 3298 ≤ r 5 := (H 5).1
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
end Leaf3360N8873

namespace Leaf3360N8877
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 66585, 80768, 87597], [0, 0, 455124, 190405, 35457, 0, 0, 0], [0, 455124, 0, 225462, 152775, 122204, 81945, 81945], [0, 190405, 225462, 0, 211064, 205570, 199713, 199713], [0, 35457, 152775, 211064, 0, 199060, 195159, 195159], [66585, 0, 122204, 205570, 199060, 0, 192800, 192800], [80768, 0, 81945, 199713, 195159, 192800, 0, 190051], [87597, 0, 81945, 199713, 195159, 192800, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1208, 1485, 2748, 2993, 3196, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2879, 3196, 3298, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG68.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG68.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1208, 1414, 2748, 2993, 3196, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2879, 3196, 3298, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2879 := (H 2).2
  have u3 : r 3 ≤ rad 3196 := (H 3).2
  have u4 : r 4 ≤ rad 3298 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1208 ≤ r 0 := (H 0).1
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2748 ≤ r 2 := (H 2).1
  have ell3 : rad 2993 ≤ r 3 := (H 3).1
  have ell4 : rad 3196 ≤ r 4 := (H 4).1
  have ell5 : rad 3298 ≤ r 5 := (H 5).1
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
end Leaf3360N8877

namespace Leaf3360N2277
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 66585, 80768, 87597], [0, 0, 414435, 210706, 114897, 61120, 0, 0], [0, 414435, 0, 219098, 137015, 99341, 34310, 34310], [0, 210706, 219098, 0, 211064, 205570, 199650, 199650], [0, 114897, 137015, 211064, 0, 199060, 195159, 195159], [66585, 61120, 99341, 205570, 199060, 0, 192800, 192800], [80768, 0, 34310, 199650, 195159, 192800, 0, 190051], [87597, 0, 34310, 199650, 195159, 192800, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2618, 2993, 3196, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1650, 1650, 2879, 3196, 3298, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG68.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG68.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2618, 2993, 3196, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1650, 2879, 3196, 3298, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1650 := (P.ru (by decide : (0:Fin 14) ≤ 1)).trans ((H 1).2)
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2879 := (H 2).2
  have u3 : r 3 ≤ rad 3196 := (H 3).2
  have u4 : r 4 ≤ rad 3298 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2618 ≤ r 2 := (H 2).1
  have ell3 : rad 2993 ≤ r 3 := (H 3).1
  have ell4 : rad 3196 ≤ r 4 := (H 4).1
  have ell5 : rad 3298 ≤ r 5 := (H 5).1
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
end Leaf3360N2277

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3360N8749.terminal
#print axioms A023393LowCert14.Leaf3360N8873.terminal
#print axioms A023393LowCert14.Leaf3360N8877.terminal
#print axioms A023393LowCert14.Leaf3360N2277.terminal
