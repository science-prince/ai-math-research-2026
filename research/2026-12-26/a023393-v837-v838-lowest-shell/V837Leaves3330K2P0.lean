import V837EarlyBase

namespace A023393EarlyTrace
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorOrders V815A023393PriorTrace

namespace L3330K2N145
def data : List (List Nat) := [[194173, 60108, 84379], [60108, 0, 478653], [84379, 478653, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1371, 1414, 3330, 3330, 3330, 3330, 3330] [1423, 1503, 3330, 3330, 3330, 3330, 3330] [1, 2, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1] [2, 0, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 3 [2, 0, 0, 0, 0] [1]
    (.split 1 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 3, 4, 5]),(3, .cut [0, 1, 4, 5, 6]),(4, .cut [1, 2, 3, 4, 5]),(5, .cut [1, 2, 3, 4, 6])])
  decide +kernel

theorem close_3330_2_145 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1371, 1414, 3330, 3330, 3330, 3330, 3330] [1423, 1503, 3330, 3330, 3330, 3330, 3330]) r) : False := by
  have u0 : r 0 ≤ rad 1423 := (H 0).2
  have u1 : r 1 ≤ rad 1503 := (H 1).2
  have ell0 : rad 1371 ≤ r 0 := (H 0).1
  have ell1 : rad 1414 ≤ r 1 := (H 1).1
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
end L3330K2N145

namespace L3330K2N19
def data : List (List Nat) := [[194173, 0, 137888], [0, 0, 407724], [137888, 407724, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1282, 1592, 3330, 3330, 3330, 3330, 3330] [1564, 1771, 3330, 3330, 3330, 3330, 3330] [1, 2, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1] [2, 0, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 3 [2, 0, 0, 0, 0] [1]
    (.split 1 [] [(0, .cut [0, 1, 2, 3, 4, 5]),(1, .cut [0, 1, 2, 3, 4, 5]),(2, .cut [0, 1, 2, 4, 5, 6]),(3, .cut [0, 1, 2, 3, 5, 6]),(4, .cut [0, 1, 2, 3, 4, 6]),(5, .cut [0, 1, 2, 3, 4, 5])])
  decide +kernel

theorem close_3330_2_19 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1282, 1592, 3330, 3330, 3330, 3330, 3330] [1564, 1771, 3330, 3330, 3330, 3330, 3330]) r) : False := by
  have u0 : r 0 ≤ rad 1564 := (H 0).2
  have u1 : r 1 ≤ rad 1771 := (H 1).2
  have ell0 : rad 1282 ≤ r 0 := (H 0).1
  have ell1 : rad 1592 ≤ r 1 := (H 1).1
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
end L3330K2N19

namespace L3330K2N289
def data : List (List Nat) := [[194173, 36793, 101426], [36793, 0, 489050], [101426, 489050, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1345, 1456, 3330, 3330, 3330, 3330, 3330] [1371, 1503, 3330, 3330, 3330, 3330, 3330] [1, 2, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1] [2, 0, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 3 [2, 0, 0, 0, 0] [1]
    (.split 1 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 3, 4, 5]),(3, .cut [0, 1, 4, 5, 6]),(4, .cut [1, 2, 3, 4, 5]),(5, .cut [1, 2, 3, 4, 6])])
  decide +kernel

theorem close_3330_2_289 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1345, 1414, 3330, 3330, 3330, 3330, 3330] [1371, 1503, 3330, 3330, 3330, 3330, 3330]) r) : False := by
  have u0 : r 0 ≤ rad 1371 := (H 0).2
  have u1 : r 1 ≤ rad 1503 := (H 1).2
  have ell0 : rad 1345 ≤ r 0 := (H 0).1
  have ell1 : rad 1456 ≤ r 1 := pair_lowers P (i:=1) (j:=0) (by decide) u0 (by norm_num [rad])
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
end L3330K2N289

namespace L3330K2N3
def data : List (List Nat) := [[194173, 131876, 131876], [131876, 0, 311270], [131876, 311270, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1564, 1564, 3330, 3330, 3330, 3330, 3330] [2129, 2129, 3330, 3330, 3330, 3330, 3330] [1, 2, 0, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1] [2, 0, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 3 [2, 0, 0, 0, 0] [1]
    (.split 1 [] [(0, .cut [0, 1, 2, 3, 4, 5]),(1, .cut [0, 1, 2, 3, 4, 5]),(2, .cut [0, 1, 2, 4, 5, 6]),(3, .cut [0, 1, 2, 3, 5, 6]),(4, .cut [0, 1, 2, 3, 4, 6]),(5, .cut [0, 1, 2, 3, 4, 5])])
  decide +kernel

theorem close_3330_2_3 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1564, 1414, 3330, 3330, 3330, 3330, 3330] [2129, 2129, 3330, 3330, 3330, 3330, 3330]) r) : False := by
  have u0 : r 0 ≤ rad 2129 := (H 0).2
  have u1 : r 1 ≤ rad 2129 := (H 1).2
  have ell0 : rad 1564 ≤ r 0 := (H 0).1
  have ell1 : rad 1564 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 7) ≤ 1))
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
end L3330K2N3

end A023393EarlyTrace
