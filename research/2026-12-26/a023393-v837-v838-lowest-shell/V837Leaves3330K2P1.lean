import V837EarlyBase

namespace A023393EarlyTrace
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorOrders V815A023393PriorTrace

namespace L3330K2N37
def data : List (List Nat) := [[194173, 88427, 88427], [88427, 0, 436810], [88427, 436810, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1423, 1423, 3330, 3330, 3330, 3330, 3330] [1564, 1592, 3330, 3330, 3330, 3330, 3330] [1, 2, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1] [2, 0, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 3 [2, 0, 0, 0, 0] [1]
    (.split 1 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 3, 4, 5]),(3, .cut [0, 1, 4, 5, 6]),(4, .cut [1, 2, 3, 4, 5]),(5, .cut [1, 2, 3, 4, 6])])
  decide +kernel

theorem close_3330_2_37 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1423, 1414, 3330, 3330, 3330, 3330, 3330] [1564, 1592, 3330, 3330, 3330, 3330, 3330]) r) : False := by
  have u0 : r 0 ≤ rad 1564 := (H 0).2
  have u1 : r 1 ≤ rad 1592 := (H 1).2
  have ell0 : rad 1423 ≤ r 0 := (H 0).1
  have ell1 : rad 1423 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 7) ≤ 1))
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 2 4 [1] l (by decide)
      ((by decide : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact H 2
    · exact H 3
    · exact H 4
    · exact H 5
    · exact H 6
end L3330K2N37

namespace L3330K2N5
def data : List (List Nat) := [[194173, 0, 166088], [0, 0, 352369], [166088, 352369, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1000, 1771, 3330, 3330, 3330, 3330, 3330] [1564, 2129, 3330, 3330, 3330, 3330, 3330] [1, 2, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1] [2, 0, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 3 [2, 0, 0, 0, 0] [1]
    (.split 1 [] [(0, .cut [0, 1, 2, 3, 4, 5]),(1, .cut [0, 1, 2, 3, 4, 5]),(2, .cut [0, 1, 2, 4, 5, 6]),(3, .cut [0, 1, 2, 3, 5, 6]),(4, .cut [0, 1, 2, 3, 4, 6]),(5, .cut [0, 1, 2, 3, 4, 5])])
  decide +kernel

theorem close_3330_2_5 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1771, 3330, 3330, 3330, 3330, 3330] [1564, 2129, 3330, 3330, 3330, 3330, 3330]) r) : False := by
  have u0 : r 0 ≤ rad 1564 := (H 0).2
  have u1 : r 1 ≤ rad 2129 := (H 1).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 1771 ≤ r 1 := (H 1).1
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 2 4 [1] l (by decide)
      ((by decide : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact H 2
    · exact H 3
    · exact H 4
    · exact H 5
    · exact H 6
end L3330K2N5

namespace L3330K2N576
def data : List (List Nat) := [[194173, 0, 112898], [0, 0, 497086], [112898, 497086, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1319, 1491, 3330, 3330, 3330, 3330, 3330] [1332, 1503, 3330, 3330, 3330, 3330, 3330] [1, 2, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1] [2, 0, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 3 [2, 0, 0, 0, 0] [1]
    (.split 1 [] [(0, .cut [0, 1, 2, 3, 4, 5]),(1, .cut [0, 1, 2, 3, 4, 5]),(2, .cut [0, 1, 2, 4, 5, 6]),(3, .cut [0, 1, 2, 3, 5, 6]),(4, .cut [0, 1, 2, 3, 4, 6]),(5, .cut [0, 1, 2, 3, 4, 5])])
  decide +kernel

theorem close_3330_2_576 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1282, 1414, 3330, 3330, 3330, 3330, 3330] [1332, 1503, 3330, 3330, 3330, 3330, 3330]) r) : False := by
  have u0 : r 0 ≤ rad 1332 := (H 0).2
  have u1 : r 1 ≤ rad 1503 := (H 1).2
  have ell0 : rad 1319 ≤ r 0 := pair_lowers P (i:=0) (j:=1) (by decide) u1 (by norm_num [rad])
  have ell1 : rad 1491 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 2 4 [1] l (by decide)
      ((by decide : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact H 2
    · exact H 3
    · exact H 4
    · exact H 5
    · exact H 6
end L3330K2N576

namespace L3330K2N577
def data : List (List Nat) := [[194173, 13515, 109500], [13515, 0, 494383], [109500, 494383, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1332, 1480, 3330, 3330, 3330, 3330, 3330] [1345, 1503, 3330, 3330, 3330, 3330, 3330] [1, 2, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1] [2, 0, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 3 [2, 0, 0, 0, 0] [1]
    (.split 1 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 3, 4, 5]),(3, .cut [0, 1, 4, 5, 6]),(4, .cut [1, 2, 3, 4, 5]),(5, .cut [1, 2, 3, 4, 6])])
  decide +kernel

theorem close_3330_2_577 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1332, 1414, 3330, 3330, 3330, 3330, 3330] [1345, 1503, 3330, 3330, 3330, 3330, 3330]) r) : False := by
  have u0 : r 0 ≤ rad 1345 := (H 0).2
  have u1 : r 1 ≤ rad 1503 := (H 1).2
  have ell0 : rad 1332 ≤ r 0 := (H 0).1
  have ell1 : rad 1480 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
  apply chart_excludes C ?_ ?_ P ?_
  · unfold MatrixOK
    decide +kernel
  · intro l h
    exact anchored_outer_seed W 1000000 0 2 4 [1] l (by decide)
      ((by decide : (0::(2::List.replicate 4 0)++[1]).Perm (List.ofFn C.tag)).trans h) part
  · intro i
    fin_cases i
    · exact ⟨ell0,u0⟩
    · exact ⟨ell1,u1⟩
    · exact H 2
    · exact H 3
    · exact H 4
    · exact H 5
    · exact H 6
end L3330K2N577

end A023393EarlyTrace
