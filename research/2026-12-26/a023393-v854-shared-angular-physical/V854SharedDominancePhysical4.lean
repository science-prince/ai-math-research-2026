import V854SharedDominanceAngular

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3470N2155
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 84646, 84646, 97494], [0, 0, 377550, 270660, 239735, 26257, 26257, 26257], [0, 377550, 0, 272137, 246353, 101082, 101082, 101082], [0, 270660, 272137, 0, 238092, 184495, 184495, 184495], [0, 239735, 246353, 238092, 0, 191073, 191073, 191073], [84646, 26257, 101082, 184495, 191073, 0, 184461, 184461], [84646, 26257, 101082, 184495, 191073, 184461, 0, 184461], [97494, 26257, 101082, 184495, 191073, 184461, 184461, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1509, 1650, 2358, 2586, 3332, 3332, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2643, 2814, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowCommon.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowCommon.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1509, 1650, 2358, 2586, 3332, 3113, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2643, 2814, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1679 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 2643 := (H 2).2
  have u3 : r 3 ≤ rad 2814 := (H 3).2
  have u4 : r 4 ≤ rad 3500 := (H 4).2
  have u5 : r 5 ≤ rad 3500 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1509 ≤ r 0 := (H 0).1
  have ell1 : rad 1650 ≤ r 1 := (H 1).1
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
end Leaf3470N2155

namespace Leaf3470N2157
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 84646, 84646, 97494], [0, 0, 395523, 264095, 167025, 0, 0, 0], [0, 395523, 0, 272137, 207520, 101082, 101082, 101082], [0, 264095, 272137, 0, 224574, 184495, 184495, 184495], [0, 167025, 207520, 224574, 0, 192846, 192846, 192846], [84646, 0, 101082, 184495, 192846, 0, 184461, 184461], [84646, 0, 101082, 184495, 192846, 184461, 0, 184461], [97494, 0, 101082, 184495, 192846, 184461, 184461, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1650, 2358, 2814, 3332, 3332, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1509, 1886, 2643, 3043, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowCommon.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowCommon.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1650, 2358, 2814, 3332, 3113, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1509, 1886, 2643, 3043, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1509 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 2643 := (H 2).2
  have u3 : r 3 ≤ rad 3043 := (H 3).2
  have u4 : r 4 ≤ rad 3500 := (H 4).2
  have u5 : r 5 ≤ rad 3500 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1650 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2814 ≤ r 3 := (H 3).1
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
end Leaf3470N2157

namespace Leaf3470N2159
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 84646, 84646, 97494], [0, 0, 377550, 270660, 193595, 26257, 26257, 26257], [0, 377550, 0, 272137, 207520, 101082, 101082, 101082], [0, 270660, 272137, 0, 224574, 184495, 184495, 184495], [0, 193595, 207520, 224574, 0, 192846, 192846, 192846], [84646, 26257, 101082, 184495, 192846, 0, 184461, 184461], [84646, 26257, 101082, 184495, 192846, 184461, 0, 184461], [97494, 26257, 101082, 184495, 192846, 184461, 184461, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1509, 1650, 2358, 2814, 3332, 3332, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2643, 3043, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowCommon.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowCommon.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1509, 1650, 2358, 2814, 3332, 3113, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2643, 3043, 3500, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1679 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 2643 := (H 2).2
  have u3 : r 3 ≤ rad 3043 := (H 3).2
  have u4 : r 4 ≤ rad 3500 := (H 4).2
  have u5 : r 5 ≤ rad 3500 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1509 ≤ r 0 := (H 0).1
  have ell1 : rad 1650 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2814 ≤ r 3 := (H 3).1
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
end Leaf3470N2159

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3470N2155.terminal
#print axioms A023393LowCert14.Leaf3470N2157.terminal
#print axioms A023393LowCert14.Leaf3470N2159.terminal
