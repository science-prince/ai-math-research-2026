import V856AngularG42

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3470N167
def M : List (List Nat) := [[127851, 0, 0, 0, 38815, 38815, 81712, 97494], [0, 0, 377550, 107296, 107296, 107296, 0, 0], [0, 377550, 0, 131094, 131094, 131094, 0, 0], [0, 107296, 131094, 0, 201420, 201420, 190699, 190699], [38815, 107296, 131094, 201420, 0, 201420, 190699, 190699], [38815, 107296, 131094, 201420, 201420, 0, 190699, 190699], [81712, 0, 0, 190699, 190699, 190699, 0, 184461], [97494, 0, 0, 190699, 190699, 190699, 184461, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1339, 1414, 2929, 3071, 3071, 3306, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 3214, 3214, 3214, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG42.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG42.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1414, 2929, 3071, 2828, 3306, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1679, 1886, 3500, 3500, 3214, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1679 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 3214 := (P.ru (by decide : (2:Fin 14) ≤ 4)).trans ((H 4).2)
  have u3 : r 3 ≤ rad 3214 := (P.ru (by decide : (3:Fin 14) ≤ 4)).trans ((H 4).2)
  have u4 : r 4 ≤ rad 3214 := (H 4).2
  have u5 : r 5 ≤ rad 3500 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 2929 ≤ r 2 := (H 2).1
  have ell3 : rad 3071 ≤ r 3 := (H 3).1
  have ell4 : rad 3071 ≤ r 4 := ell3.trans (P.ru (by decide : (3:Fin 14) ≤ 4))
  have ell5 : rad 3306 ≤ r 5 := (H 5).1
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
end Leaf3470N167

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3470N167.terminal
