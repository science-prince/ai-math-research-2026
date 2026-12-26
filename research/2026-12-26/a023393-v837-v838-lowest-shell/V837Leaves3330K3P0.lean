import V837EarlyBase

namespace A023393EarlyTrace
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorOrders V815A023393PriorTrace

namespace L3330K3N2
def data : List (List Nat) := [[194173, 0, 84379, 186841], [0, 0, 352369, 352369], [84379, 352369, 0, 311270], [186841, 352369, 311270, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1000, 1414, 1999, 3330, 3330, 3330, 3330] [1564, 2129, 2129, 3330, 3330, 3330, 3330] [1, 2, 3, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1, 2] [3, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 4 [3, 0, 0, 0] [1, 2]
    (.split 1 [] [(0, .split 2 [] [(0, .cut [1, 2, 3]),(1, .cut [1, 2, 3]),(2, .cut [1, 2, 3]),(3, .cut [1, 2, 4]),(4, .cut [1, 2, 5]),(5, .cut [1, 2, 6])]),(1, .split 2 [] [(0, .cut [1, 2, 3]),(1, .cut [1, 2, 3]),(2, .cut [1, 2, 3]),(3, .cut [1, 2, 4]),(4, .cut [1, 2, 5]),(5, .cut [1, 2, 6])]),(2, .split 2 [] [(0, .cut [1, 2, 4]),(1, .cut [1, 2, 4]),(2, .cut [1, 3, 4]),(3, .cut [1, 3, 4]),(4, .cut [1, 3, 5]),(5, .cut [1, 3, 6])]),(3, .split 2 [] [(0, .cut [1, 2, 5]),(1, .cut [1, 2, 5]),(2, .cut [1, 3, 5]),(3, .cut [1, 4, 5]),(4, .cut [1, 4, 5]),(5, .cut [1, 4, 6])]),(4, .split 2 [] [(0, .cut [1, 2, 6]),(1, .cut [1, 2, 6]),(2, .cut [1, 3, 6]),(3, .cut [1, 4, 6]),(4, .cut [1, 5, 6]),(5, .cut [1, 5, 6])])])
  decide +kernel

theorem close_3330_3_2 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1414, 1999, 3330, 3330, 3330, 3330] [1564, 2129, 2129, 3330, 3330, 3330, 3330]) r) : False := by
  have u0 : r 0 ≤ rad 1564 := (H 0).2
  have u1 : r 1 ≤ rad 2129 := (H 1).2
  have u2 : r 2 ≤ rad 2129 := (H 2).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
  have ell2 : rad 1999 ≤ r 2 := (H 2).1
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 3 3 [1, 2] l (by decide)
      ((by decide : (0::(3::List.replicate 3 0)++[1, 2]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact ⟨ell2,u2⟩
    · exact H 3
    · exact H 4
    · exact H 5
    · exact H 6
end L3330K3N2

namespace L3330K3N3
def data : List (List Nat) := [[194173, 131876, 131876, 186841], [131876, 0, 311270, 311270], [131876, 311270, 0, 311270], [186841, 311270, 311270, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1564, 1564, 1999, 3330, 3330, 3330, 3330] [2129, 2129, 2129, 3330, 3330, 3330, 3330] [1, 2, 3, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1, 2] [3, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 4 [3, 0, 0, 0] [1, 2]
    (.split 1 [] [(0, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 2, 3, 4]),(3, .cut [0, 1, 2, 3, 5]),(4, .cut [0, 1, 2, 3, 4]),(5, .cut [0, 1, 2, 3, 4])]),(1, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 2, 3, 4]),(3, .cut [0, 1, 2, 3, 5]),(4, .cut [0, 1, 2, 3, 4]),(5, .cut [0, 1, 2, 3, 4])]),(2, .split 2 [] [(0, .cut [0, 1, 2, 3, 5]),(1, .cut [0, 1, 2, 3, 5]),(2, .cut [0, 1, 3, 4, 5]),(3, .cut [0, 1, 3, 4, 5]),(4, .cut [0, 1, 3, 4, 6]),(5, .cut [0, 1, 3, 4, 5])]),(3, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 3, 4, 6]),(3, .cut [0, 1, 4, 5, 6]),(4, .cut [0, 1, 4, 5, 6]),(5, .cut [1, 2, 3, 4, 6])]),(4, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 3, 4, 5]),(3, .cut [1, 2, 3, 4, 6]),(4, .cut [1, 2, 3, 4, 5]),(5, .cut [1, 2, 3, 4, 5])])])
  decide +kernel

theorem close_3330_3_3 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1564, 1414, 1999, 3330, 3330, 3330, 3330] [2129, 2129, 2129, 3330, 3330, 3330, 3330]) r) : False := by
  have u0 : r 0 ≤ rad 2129 := (H 0).2
  have u1 : r 1 ≤ rad 2129 := (H 1).2
  have u2 : r 2 ≤ rad 2129 := (H 2).2
  have ell0 : rad 1564 ≤ r 0 := (H 0).1
  have ell1 : rad 1564 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 7) ≤ 1))
  have ell2 : rad 1999 ≤ r 2 := (H 2).1
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 3 3 [1, 2] l (by decide)
      ((by decide : (0::(3::List.replicate 3 0)++[1, 2]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact ⟨ell2,u2⟩
    · exact H 3
    · exact H 4
    · exact H 5
    · exact H 6
end L3330K3N3

end A023393EarlyTrace
