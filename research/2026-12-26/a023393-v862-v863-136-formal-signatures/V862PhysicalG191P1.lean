import V862AngularG191

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3360N2147
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 75591, 75591, 87597], [0, 0, 414435, 274697, 243566, 85838, 85838, 85838], [0, 414435, 0, 274697, 243566, 85838, 85838, 85838], [0, 274697, 274697, 0, 240407, 194943, 194943, 194943], [0, 243566, 243566, 240407, 0, 199352, 199352, 199352], [75591, 85838, 85838, 194943, 199352, 0, 190051, 190051], [75591, 85838, 85838, 194943, 199352, 190051, 0, 190051], [87597, 85838, 85838, 194943, 199352, 190051, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1494, 1494, 2358, 2586, 3257, 3257, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1650, 1650, 2618, 2789, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG191.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG191.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1494, 1414, 2358, 2586, 3257, 3113, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1650, 2618, 2789, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1650 := (P.ru (by decide : (0:Fin 14) ≤ 1)).trans ((H 1).2)
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2618 := (H 2).2
  have u3 : r 3 ≤ rad 2789 := (H 3).2
  have u4 : r 4 ≤ rad 3400 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1494 ≤ r 0 := (H 0).1
  have ell1 : rad 1494 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 14) ≤ 1))
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2586 ≤ r 3 := (H 3).1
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
end Leaf3360N2147

namespace Leaf3360N2159
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 75591, 75591, 87597], [0, 0, 377550, 275016, 204313, 91836, 91836, 91836], [0, 377550, 0, 275100, 216422, 131046, 131046, 131046], [0, 275016, 275100, 0, 228251, 194943, 194943, 194943], [0, 204313, 216422, 228251, 0, 198595, 198595, 198595], [75591, 91836, 131046, 194943, 198595, 0, 190051, 190051], [75591, 91836, 131046, 194943, 198595, 190051, 0, 190051], [87597, 91836, 131046, 194943, 198595, 190051, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1509, 1650, 2358, 2789, 3257, 3257, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2618, 2993, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG191.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG191.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1509, 1650, 2358, 2789, 3257, 3113, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2618, 2993, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1679 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 2618 := (H 2).2
  have u3 : r 3 ≤ rad 2993 := (H 3).2
  have u4 : r 4 ≤ rad 3400 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1509 ≤ r 0 := (H 0).1
  have ell1 : rad 1650 ≤ r 1 := (H 1).1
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
end Leaf3360N2159

namespace Leaf3360N2155
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 75591, 75591, 87597], [0, 0, 377550, 275016, 244400, 91836, 91836, 91836], [0, 377550, 0, 275100, 250339, 131046, 131046, 131046], [0, 275016, 275100, 0, 240407, 194943, 194943, 194943], [0, 244400, 250339, 240407, 0, 199352, 199352, 199352], [75591, 91836, 131046, 194943, 199352, 0, 190051, 190051], [75591, 91836, 131046, 194943, 199352, 190051, 0, 190051], [87597, 91836, 131046, 194943, 199352, 190051, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1509, 1650, 2358, 2586, 3257, 3257, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2618, 2789, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG191.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG191.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1509, 1650, 2358, 2586, 3257, 3113, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 2618, 2789, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1679 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 2618 := (H 2).2
  have u3 : r 3 ≤ rad 2789 := (H 3).2
  have u4 : r 4 ≤ rad 3400 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1509 ≤ r 0 := (H 0).1
  have ell1 : rad 1650 ≤ r 1 := (H 1).1
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2586 ≤ r 3 := (H 3).1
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
end Leaf3360N2155

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3360N2147.terminal
#print axioms A023393LowCert14.Leaf3360N2159.terminal
#print axioms A023393LowCert14.Leaf3360N2155.terminal
