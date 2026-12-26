import V856AngularG7

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3440N287
def M : List (List Nat) := [[127851, 0, 0, 0, 74507, 74507, 74507, 95031], [0, 0, 377550, 202003, 0, 0, 0, 0], [0, 377550, 0, 229965, 110868, 110868, 110868, 110868], [0, 202003, 229965, 0, 194324, 194324, 194324, 194324], [74507, 0, 110868, 194324, 0, 186103, 186103, 186103], [74507, 0, 110868, 194324, 186103, 0, 186103, 186103], [74507, 0, 110868, 194324, 186103, 186103, 0, 186103], [95031, 0, 110868, 194324, 186103, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1650, 2636, 3249, 3249, 3249, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2914, 3470, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG7.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG7.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1650, 2636, 3249, 2828, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2914, 3470, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1679 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 2914 := (H 2).2
  have u3 : r 3 ≤ rad 3470 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1650 ≤ r 1 := (H 1).1
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 3249 ≤ r 3 := (H 3).1
  have ell4 : rad 3249 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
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
end Leaf3440N287

namespace Leaf3440N305
def M : List (List Nat) := [[127851, 0, 0, 0, 74507, 74507, 74507, 95031], [0, 0, 367593, 230554, 0, 0, 0, 0], [0, 367593, 0, 267975, 153410, 153410, 153410, 153410], [0, 230554, 267975, 0, 187693, 187693, 187693, 187693], [74507, 0, 153410, 187693, 0, 186103, 186103, 186103], [74507, 0, 153410, 187693, 186103, 0, 186103, 186103], [74507, 0, 153410, 187693, 186103, 186103, 0, 186103], [95031, 0, 153410, 187693, 186103, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1000, 1886, 2358, 3249, 3249, 3249, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2122, 2636, 3470, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG7.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG7.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1886, 2358, 3249, 2828, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2122, 2636, 3470, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 2122 := (H 1).2
  have u2 : r 2 ≤ rad 2636 := (H 2).2
  have u3 : r 3 ≤ rad 3470 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 1886 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 3249 ≤ r 3 := (H 3).1
  have ell4 : rad 3249 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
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
end Leaf3440N305

namespace Leaf3440N307
def M : List (List Nat) := [[127851, 0, 0, 0, 74507, 74507, 74507, 95031], [0, 0, 317329, 230554, 0, 0, 0, 0], [0, 317329, 0, 260040, 175527, 175527, 175527, 175527], [0, 230554, 260040, 0, 187693, 187693, 187693, 187693], [74507, 0, 175527, 187693, 0, 186103, 186103, 186103], [74507, 0, 175527, 187693, 186103, 0, 186103, 186103], [74507, 0, 175527, 187693, 186103, 186103, 0, 186103], [95031, 0, 175527, 187693, 186103, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1000, 2122, 2358, 3249, 3249, 3249, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2358, 2636, 3470, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG7.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG7.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 2122, 2358, 3249, 2828, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2358, 2636, 3470, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 2358 := (H 1).2
  have u2 : r 2 ≤ rad 2636 := (H 2).2
  have u3 : r 3 ≤ rad 3470 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 2122 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 3249 ≤ r 3 := (H 3).1
  have ell4 : rad 3249 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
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
end Leaf3440N307

namespace Leaf3440N309
def M : List (List Nat) := [[127851, 0, 0, 0, 74507, 74507, 74507, 95031], [0, 0, 367593, 108712, 0, 0, 0, 0], [0, 367593, 0, 238478, 153410, 153410, 153410, 153410], [0, 108712, 238478, 0, 194324, 194324, 194324, 194324], [74507, 0, 153410, 194324, 0, 186103, 186103, 186103], [74507, 0, 153410, 194324, 186103, 0, 186103, 186103], [74507, 0, 153410, 194324, 186103, 186103, 0, 186103], [95031, 0, 153410, 194324, 186103, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1000, 1886, 2636, 3249, 3249, 3249, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2122, 2914, 3470, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG7.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG7.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1886, 2636, 3249, 2828, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2122, 2914, 3470, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 2122 := (H 1).2
  have u2 : r 2 ≤ rad 2914 := (H 2).2
  have u3 : r 3 ≤ rad 3470 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 1886 ≤ r 1 := (H 1).1
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 3249 ≤ r 3 := (H 3).1
  have ell4 : rad 3249 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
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
end Leaf3440N309

namespace Leaf3440N311
def M : List (List Nat) := [[127851, 0, 0, 0, 74507, 74507, 74507, 95031], [0, 0, 317329, 108712, 0, 0, 0, 0], [0, 317329, 0, 238854, 175527, 175527, 175527, 175527], [0, 108712, 238854, 0, 194324, 194324, 194324, 194324], [74507, 0, 175527, 194324, 0, 186103, 186103, 186103], [74507, 0, 175527, 194324, 186103, 0, 186103, 186103], [74507, 0, 175527, 194324, 186103, 186103, 0, 186103], [95031, 0, 175527, 194324, 186103, 186103, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1000, 2122, 2636, 3249, 3249, 3249, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2358, 2914, 3470, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG7.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG7.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 2122, 2636, 3249, 2828, 3113, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 2358, 2914, 3470, 3470, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 2358 := (H 1).2
  have u2 : r 2 ≤ rad 2914 := (H 2).2
  have u3 : r 3 ≤ rad 3470 := (H 3).2
  have u4 : r 4 ≤ rad 3470 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 2122 ≤ r 1 := (H 1).1
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 3249 ≤ r 3 := (H 3).1
  have ell4 : rad 3249 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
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
end Leaf3440N311

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3440N287.terminal
#print axioms A023393LowCert14.Leaf3440N305.terminal
#print axioms A023393LowCert14.Leaf3440N307.terminal
#print axioms A023393LowCert14.Leaf3440N309.terminal
#print axioms A023393LowCert14.Leaf3440N311.terminal
