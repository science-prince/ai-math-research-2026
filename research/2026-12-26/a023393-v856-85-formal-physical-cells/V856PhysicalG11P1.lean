import V856AngularG11

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3440N573
def M : List (List Nat) := [[127851, 0, 0, 0, 19978, 74507, 74507, 95031], [0, 0, 377550, 202003, 90838, 0, 0, 0], [0, 377550, 0, 229965, 167067, 110868, 110868, 110868], [0, 202003, 229965, 0, 207638, 194324, 194324, 194324], [19978, 90838, 167067, 207638, 0, 191305, 191305, 191305], [74507, 0, 110868, 194324, 191305, 0, 186103, 186103], [74507, 0, 110868, 194324, 191305, 186103, 0, 186103], [95031, 0, 110868, 194324, 191305, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1650, 2636, 3028, 3249, 3249, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2914, 3249, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG11.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG11.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1650, 2636, 3028, 3249, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2914, 3249, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1679 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 2914 := (H 2).2
  have u3 : r 3 ≤ rad 3249 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1650 ≤ r 1 := (H 1).1
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 3028 ≤ r 3 := (H 3).1
  have ell4 : rad 3249 ≤ r 4 := (H 4).1
  have ell5 : rad 3249 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3440N573

namespace Leaf3440N609
def M : List (List Nat) := [[127851, 0, 0, 0, 19978, 74507, 74507, 95031], [0, 0, 367593, 230554, 0, 0, 0, 0], [0, 367593, 0, 267975, 191062, 153410, 153410, 153410], [0, 230554, 267975, 0, 209688, 187693, 187693, 187693], [19978, 0, 191062, 209688, 0, 191305, 191305, 191305], [74507, 0, 153410, 187693, 191305, 0, 186103, 186103], [74507, 0, 153410, 187693, 191305, 186103, 0, 186103], [95031, 0, 153410, 187693, 191305, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1000, 1886, 2358, 3028, 3249, 3249, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2122, 2636, 3249, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG11.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG11.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1886, 2358, 3028, 3249, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2122, 2636, 3249, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 2122 := (H 1).2
  have u2 : r 2 ≤ rad 2636 := (H 2).2
  have u3 : r 3 ≤ rad 3249 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 1886 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 3028 ≤ r 3 := (H 3).1
  have ell4 : rad 3249 ≤ r 4 := (H 4).1
  have ell5 : rad 3249 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3440N609

namespace Leaf3440N613
def M : List (List Nat) := [[127851, 0, 0, 0, 19978, 74507, 74507, 95031], [0, 0, 317329, 230554, 0, 0, 0, 0], [0, 317329, 0, 260040, 203757, 175527, 175527, 175527], [0, 230554, 260040, 0, 209688, 187693, 187693, 187693], [19978, 0, 203757, 209688, 0, 191305, 191305, 191305], [74507, 0, 175527, 187693, 191305, 0, 186103, 186103], [74507, 0, 175527, 187693, 191305, 186103, 0, 186103], [95031, 0, 175527, 187693, 191305, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1000, 2122, 2358, 3028, 3249, 3249, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2358, 2636, 3249, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG11.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG11.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 2122, 2358, 3028, 3249, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2358, 2636, 3249, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 2358 := (H 1).2
  have u2 : r 2 ≤ rad 2636 := (H 2).2
  have u3 : r 3 ≤ rad 3249 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 2122 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 3028 ≤ r 3 := (H 3).1
  have ell4 : rad 3249 ≤ r 4 := (H 4).1
  have ell5 : rad 3249 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3440N613

namespace Leaf3440N617
def M : List (List Nat) := [[127851, 0, 0, 0, 19978, 74507, 74507, 95031], [0, 0, 367593, 108712, 0, 0, 0, 0], [0, 367593, 0, 238478, 191062, 153410, 153410, 153410], [0, 108712, 238478, 0, 207638, 194324, 194324, 194324], [19978, 0, 191062, 207638, 0, 191305, 191305, 191305], [74507, 0, 153410, 194324, 191305, 0, 186103, 186103], [74507, 0, 153410, 194324, 191305, 186103, 0, 186103], [95031, 0, 153410, 194324, 191305, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1000, 1886, 2636, 3028, 3249, 3249, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2122, 2914, 3249, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG11.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG11.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1886, 2636, 3028, 3249, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2122, 2914, 3249, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 2122 := (H 1).2
  have u2 : r 2 ≤ rad 2914 := (H 2).2
  have u3 : r 3 ≤ rad 3249 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 1886 ≤ r 1 := (H 1).1
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 3028 ≤ r 3 := (H 3).1
  have ell4 : rad 3249 ≤ r 4 := (H 4).1
  have ell5 : rad 3249 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3440N617

namespace Leaf3440N621
def M : List (List Nat) := [[127851, 0, 0, 0, 19978, 74507, 74507, 95031], [0, 0, 317329, 108712, 0, 0, 0, 0], [0, 317329, 0, 238854, 203757, 175527, 175527, 175527], [0, 108712, 238854, 0, 207638, 194324, 194324, 194324], [19978, 0, 203757, 207638, 0, 191305, 191305, 191305], [74507, 0, 175527, 194324, 191305, 0, 186103, 186103], [74507, 0, 175527, 194324, 191305, 186103, 0, 186103], [95031, 0, 175527, 194324, 191305, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1000, 2122, 2636, 3028, 3249, 3249, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2358, 2914, 3249, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG11.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG11.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 2122, 2636, 3028, 3249, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2358, 2914, 3249, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 2358 := (H 1).2
  have u2 : r 2 ≤ rad 2914 := (H 2).2
  have u3 : r 3 ≤ rad 3249 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 2122 ≤ r 1 := (H 1).1
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 3028 ≤ r 3 := (H 3).1
  have ell4 : rad 3249 ≤ r 4 := (H 4).1
  have ell5 : rad 3249 ≤ r 5 := ell4.trans (P.ru (by decide : (4:Fin 14) ≤ 5))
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
end Leaf3440N621

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3440N573.terminal
#print axioms A023393LowCert14.Leaf3440N609.terminal
#print axioms A023393LowCert14.Leaf3440N613.terminal
#print axioms A023393LowCert14.Leaf3440N617.terminal
#print axioms A023393LowCert14.Leaf3440N621.terminal
