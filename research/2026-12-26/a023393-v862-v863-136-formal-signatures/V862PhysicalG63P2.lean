import V862AngularG63

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3470N18183
def M : List (List Nat) := [[127851, 0, 0, 0, 59710, 59710, 59710, 97494], [0, 0, 437879, 198187, 78848, 78848, 54806, 0], [0, 437879, 0, 219379, 141633, 141633, 131558, 49031], [0, 198187, 219379, 0, 206232, 206232, 204409, 193397], [59710, 78848, 141633, 206232, 0, 197791, 196676, 189708], [59710, 78848, 141633, 206232, 197791, 0, 196676, 189708], [59710, 54806, 131558, 204409, 196676, 196676, 0, 189035], [97494, 0, 49031, 193397, 189708, 189708, 189035, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1532, 2786, 3157, 3157, 3157, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1650, 2929, 3271, 3271, 3306, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowChosenG63.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowChosenG63.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1532, 2786, 3157, 2828, 3113, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1494, 1650, 2929, 3271, 3271, 3306, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1494 := (H 0).2
  have u1 : r 1 ≤ rad 1650 := (H 1).2
  have u2 : r 2 ≤ rad 2929 := (H 2).2
  have u3 : r 3 ≤ rad 3271 := (H 3).2
  have u4 : r 4 ≤ rad 3271 := (H 4).2
  have u5 : r 5 ≤ rad 3306 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1532 ≤ r 1 := (H 1).1
  have ell2 : rad 2786 ≤ r 2 := (H 2).1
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
end Leaf3470N18183

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3470N18183.terminal
