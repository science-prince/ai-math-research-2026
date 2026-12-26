import V842BoxFourteen

namespace A023393LowCert14
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders

namespace Leaf3470N2081
def M : List (List Nat) := [[127851, 0, 0, 0, 0, 61025, 84646, 97494], [0, 0, 455124, 240378, 183810, 0, 0, 0], [0, 455124, 0, 270020, 238246, 110336, 0, 0], [0, 240378, 270020, 0, 238092, 201725, 184495, 184495], [0, 183810, 238246, 238092, 0, 204299, 191073, 191073], [61025, 0, 110336, 201725, 204299, 0, 188503, 188503], [84646, 0, 0, 184495, 191073, 188503, 0, 184461], [97494, 0, 0, 184495, 191073, 188503, 184461, 0]]
def WN (i j : Nat) : Nat := (M.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 14 := fromTables 14 [1077, 1485, 2358, 2586, 3164, 3332, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2643, 2814, 3332, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0, 0, 0, 0] WN
def tape : List String := ["HHBCDEFGHHDEFGHABIEFGHABCDIFGHABCDEIGHABCDEFIHABCDEFG"]
theorem part : Part W 1000000 0 [6,5,4,3,2,1] [7,0,0,0,0,0,0] := by
  apply A023393LowTape.compactCheck_sound W 1000000 0 8 [7,0,0,0,0,0,0] [6,5,4,3,2,1]
    (tape.flatMap decode) []
  decide +kernel
theorem terminal {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 2358, 2586, 3164, 3332, 3470, 5013, 5013, 5013, 5013, 5013, 5013, 5013] [1339, 1685, 2643, 2814, 3332, 3500, 3500, 5013, 5013, 5013, 5013, 5013, 5013, 5013]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 1685 := (H 1).2
  have u2 : r 2 ≤ rad 2643 := (H 2).2
  have u3 : r 3 ≤ rad 2814 := (H 3).2
  have u4 : r 4 ≤ rad 3332 := (H 4).2
  have u5 : r 5 ≤ rad 3500 := (H 5).2
  have u6 : r 6 ≤ rad 3500 := (H 6).2
  have ell0 : rad 1077 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1485 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  have ell2 : rad 2358 ≤ r 2 := (H 2).1
  have ell3 : rad 2586 ≤ r 3 := (H 3).1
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
end Leaf3470N2081

end A023393LowCert14
#print axioms A023393LowCert14.Leaf3470N2081.terminal
