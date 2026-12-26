import V856AngularG179

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3440N2097
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 58157, 82061, 95031], [0, 0, 455124, 177091, 177091, 0, 0, 0], [0, 455124, 0, 234752, 234752, 118485, 34299, 34299], [0, 177091, 234752, 0, 229749, 205511, 194324, 194324], [0, 177091, 234752, 229749, 0, 205511, 194324, 194324], [58157, 0, 118485, 205511, 205511, 0, 190075, 190075], [82061, 0, 34299, 194324, 194324, 190075, 0, 186103], [95031, 0, 34299, 194324, 194324, 190075, 186103, 0]]
def WN (i j : Nat) : Nat := A023393LowTape.matrixN M i j
def W : Nat → Nat → ℤ := A023393LowTape.matrixZ M
def C : Chart 14 := fromTables 14 [1077, 1485, 2636, 2636, 3149, 3309, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2832, 2832, 3309, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  have p := A023393LowTape.matrix_mono (A:=A023393LowSharedG179.M) (B:=M) (by decide +kernel)
  exact A023393LowTape.part_mono p A023393LowSharedG179.angular

theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2636, 2586, 3149, 3309, 3440, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2914, 2832, 3309, 3470, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2832 := (P.ru (by decide : (2:Fin 14) ≤ 3)).trans ((H 3).2)
  have u3 : r 3 ≤ rad 2832 := (H 3).2
  have u4 : r 4 ≤ rad 3309 := (H 4).2
  have u5 : r 5 ≤ rad 3470 := (H 5).2
  have u6 : r 6 ≤ rad 3470 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2636 ≤ r 2 := (H 2).1
  have ell3 : rad 2636 ≤ r 3 := ell2.trans (P.ru (by decide : (2:Fin 14) ≤ 3))
  have ell4 : rad 3149 ≤ r 4 := (H 4).1
  have ell5 : rad 3309 ≤ r 5 := (H 5).1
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
end Leaf3440N2097

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3440N2097.terminal
