import V856AngularG64

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3400N2163
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 79437, 79437, 91484], [0, 0, 414435, 237670, 237670, 64926, 64926, 64926], [0, 414435, 0, 237670, 237670, 64926, 64926, 64926], [0, 237670, 237670, 0, 230771, 196607, 196607, 196607], [0, 237670, 237670, 230771, 0, 196607, 196607, 196607], [79437, 64926, 64926, 196607, 196607, 0, 187774, 187774], [79437, 64926, 64926, 196607, 196607, 187774, 0, 187774], [91484, 64926, 64926, 196607, 196607, 187774, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1494, 1494, 2628, 2628, 3287, 3287, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1650, 1650, 2820, 2820, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG64.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG64.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1494, 1414, 2628, 2586, 3287, 3113, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1650, 2899, 2820, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1650 := (P.ru (by decide : (0:Fin 14) ≤ 1)).trans ((H 1).2)
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2820 := (P.ru (by decide : (2:Fin 14) ≤ 3)).trans ((H 3).2)
  have u3 : r 3 ≤ rad 2820 := (H 3).2
  have u4 : r 4 ≤ rad 3440 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1494 ≤ r 0 := (H 0).1
  have ell1 : rad 1494 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 14) ≤ 1))
  have ell2 : rad 2628 ≤ r 2 := (H 2).1
  have ell3 : rad 2628 ≤ r 3 := ell2.trans (P.ru (by decide : (2:Fin 14) ≤ 3))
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
end Leaf3400N2163

namespace Leaf3360N4495
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 80768, 80768, 87597], [0, 0, 414435, 274697, 154514, 85838, 85838, 85838], [0, 414435, 0, 274697, 154514, 85838, 85838, 85838], [0, 274697, 274697, 0, 214743, 197978, 197978, 197978], [0, 154514, 154514, 214743, 0, 195159, 195159, 195159], [80768, 85838, 85838, 197978, 195159, 0, 190051, 190051], [80768, 85838, 85838, 197978, 195159, 190051, 0, 190051], [87597, 85838, 85838, 197978, 195159, 190051, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1494, 1494, 2488, 2993, 3298, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1650, 1650, 2618, 3196, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG64.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG64.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1494, 1414, 2488, 2993, 3298, 3113, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1650, 2618, 3196, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1650 := (P.ru (by decide : (0:Fin 14) ≤ 1)).trans ((H 1).2)
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2618 := (H 2).2
  have u3 : r 3 ≤ rad 3196 := (H 3).2
  have u4 : r 4 ≤ rad 3400 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1494 ≤ r 0 := (H 0).1
  have ell1 : rad 1494 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 14) ≤ 1))
  have ell2 : rad 2488 ≤ r 2 := (H 2).1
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
end Leaf3360N4495

namespace Leaf3360N4493
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 80768, 80768, 87597], [0, 0, 414435, 295820, 154514, 85838, 85838, 85838], [0, 414435, 0, 295820, 154514, 85838, 85838, 85838], [0, 295820, 295820, 0, 214604, 194943, 194943, 194943], [0, 154514, 154514, 214604, 0, 195159, 195159, 195159], [80768, 85838, 85838, 194943, 195159, 0, 190051, 190051], [80768, 85838, 85838, 194943, 195159, 190051, 0, 190051], [87597, 85838, 85838, 194943, 195159, 190051, 190051, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1494, 1494, 2358, 2993, 3298, 3298, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1650, 1650, 2488, 3196, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG64.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG64.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1494, 1414, 2358, 2993, 3298, 3113, 3360, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1650, 2488, 3196, 3400, 3400, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1650 := (P.ru (by decide : (0:Fin 14) ≤ 1)).trans ((H 1).2)
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2488 := (H 2).2
  have u3 : r 3 ≤ rad 3196 := (H 3).2
  have u4 : r 4 ≤ rad 3400 := (H 4).2
  have u5 : r 5 ≤ rad 3400 := (H 5).2
  have u6 : r 6 ≤ rad 3400 := (H 6).2
  have ell0 : rad 1494 ≤ r 0 := (H 0).1
  have ell1 : rad 1494 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 14) ≤ 1))
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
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
end Leaf3360N4493

namespace Leaf3400N2147
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 79437, 79437, 91484], [0, 0, 414435, 272930, 241674, 64926, 64926, 64926], [0, 414435, 0, 272930, 241674, 64926, 64926, 64926], [0, 272930, 272930, 0, 239475, 190835, 190835, 190835], [0, 241674, 241674, 239475, 0, 196094, 196094, 196094], [79437, 64926, 64926, 190835, 196094, 0, 187774, 187774], [79437, 64926, 64926, 190835, 196094, 187774, 0, 187774], [91484, 64926, 64926, 190835, 196094, 187774, 187774, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1494, 1494, 2358, 2586, 3287, 3287, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1650, 1650, 2628, 2799, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG64.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG64.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1494, 1414, 2358, 2586, 3287, 3113, 3400, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1650, 2628, 2799, 3440, 3440, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1650 := (P.ru (by decide : (0:Fin 14) ≤ 1)).trans ((H 1).2)
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2628 := (H 2).2
  have u3 : r 3 ≤ rad 2799 := (H 3).2
  have u4 : r 4 ≤ rad 3440 := (H 4).2
  have u5 : r 5 ≤ rad 3440 := (H 5).2
  have u6 : r 6 ≤ rad 3440 := (H 6).2
  have ell0 : rad 1494 ≤ r 0 := (H 0).1
  have ell1 : rad 1494 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 14) ≤ 1))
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
end Leaf3400N2147

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3400N2163.terminal
#print axioms A023393LowCert14.Leaf3360N4495.terminal
#print axioms A023393LowCert14.Leaf3360N4493.terminal
#print axioms A023393LowCert14.Leaf3400N2147.terminal
