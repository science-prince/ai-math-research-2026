import V854SharedDominanceAngular

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3470N2101
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 61025, 84646, 97494], [0, 0, 455124, 136358, 64677, 0, 0, 0], [0, 455124, 0, 215280, 190615, 110336, 0, 0], [0, 136358, 215280, 0, 217075, 203026, 192021, 192021], [0, 64677, 190615, 217075, 0, 201161, 192846, 192846], [61025, 0, 110336, 203026, 201161, 0, 188503, 188503], [84646, 0, 0, 192021, 192846, 188503, 0, 184461], [97494, 0, 0, 192021, 192846, 188503, 184461, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1077, 1485, 2643, 2843, 3164, 3332, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2929, 3043, 3332, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowCommon.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowCommon.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2643, 2843, 3164, 3332, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2929, 3043, 3332, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2929 := (H 2).2
  have u3 : r 3 ≤ rad 3043 := (H 3).2
  have u4 : r 4 ≤ rad 3332 := (H 4).2
  have u5 : r 5 ≤ rad 3500 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2643 ≤ r 2 := (H 2).1
  have ell3 : rad 2843 ≤ r 3 := (H 3).1
  have ell4 : rad 3164 ≤ r 4 := (H 4).1
  have ell5 : rad 3332 ≤ r 5 := (H 5).1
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
end Leaf3470N2101

namespace Leaf3470N1051
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 84646, 84646, 97494], [0, 0, 455124, 136358, 64677, 0, 0, 0], [0, 455124, 0, 215280, 190615, 0, 0, 0], [0, 136358, 215280, 0, 217075, 192021, 192021, 192021], [0, 64677, 190615, 217075, 0, 192846, 192846, 192846], [84646, 0, 0, 192021, 192846, 0, 184461, 184461], [84646, 0, 0, 192021, 192846, 184461, 0, 184461], [97494, 0, 0, 192021, 192846, 184461, 184461, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1077, 1485, 2643, 2843, 3332, 3332, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2929, 3043, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowCommon.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowCommon.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2643, 2843, 3332, 3113, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2929, 3043, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2929 := (H 2).2
  have u3 : r 3 ≤ rad 3043 := (H 3).2
  have u4 : r 4 ≤ rad 3500 := (H 4).2
  have u5 : r 5 ≤ rad 3500 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2643 ≤ r 2 := (H 2).1
  have ell3 : rad 2843 ≤ r 3 := (H 3).1
  have ell4 : rad 3332 ≤ r 4 := (H 4).1
  have ell5 : rad 3332 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3470N1051

namespace Leaf3470N1073
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 84646, 84646, 97494], [0, 0, 414435, 264095, 226220, 0, 0, 0], [0, 414435, 0, 267608, 233090, 0, 0, 0], [0, 264095, 267608, 0, 238092, 184495, 184495, 184495], [0, 226220, 233090, 238092, 0, 191073, 191073, 191073], [84646, 0, 0, 184495, 191073, 0, 184461, 184461], [84646, 0, 0, 184495, 191073, 184461, 0, 184461], [97494, 0, 0, 184495, 191073, 184461, 184461, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2358, 2586, 3332, 3332, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1650, 1650, 2643, 2814, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowCommon.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowCommon.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2358, 2586, 3332, 3113, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1650, 2643, 2814, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1650 := (P.ru (by decide : (0:Fin 14) ≤ 1)).trans ((H 1).2)
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2643 := (H 2).2
  have u3 : r 3 ≤ rad 2814 := (H 3).2
  have u4 : r 4 ≤ rad 3500 := (H 4).2
  have u5 : r 5 ≤ rad 3500 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2586 ≤ r 3 := (H 3).1
  have ell4 : rad 3332 ≤ r 4 := (H 4).1
  have ell5 : rad 3332 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3470N1073

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3470N2101.terminal
#print axioms A023393LowCert14.Leaf3470N1051.terminal
#print axioms A023393LowCert14.Leaf3470N1073.terminal
