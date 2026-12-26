import V837EarlyBase

namespace A023393EarlyTrace
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorOrders V815A023393PriorTrace

namespace L3500K3N50
def data : List (List Nat) := [[184461, 109127, 109127, 175226], [109127, 0, 345110, 306597], [109127, 345110, 0, 298395], [175226, 306597, 298395, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1679, 1679, 2178, 3500, 3500, 3500, 3500] [1848, 2018, 2358, 3500, 3500, 3500, 3500] [1, 2, 3, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1, 2] [3, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 4 [3, 0, 0, 0] [1, 2]
    (.split 1 [] [(0, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 2, 3, 4]),(3, .cut [0, 1, 2, 4, 5]),(4, .cut [0, 1, 2, 5, 6]),(5, .cut [1, 2, 3, 4, 6])]),(1, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 2, 3, 4]),(3, .cut [0, 1, 2, 4, 5]),(4, .cut [0, 1, 2, 5, 6]),(5, .cut [1, 2, 3, 4, 6])]),(2, .split 2 [] [(0, .cut [0, 1, 2, 4, 5]),(1, .cut [0, 1, 2, 4, 5]),(2, .cut [0, 1, 3, 4, 5]),(3, .cut [0, 1, 3, 4, 5]),(4, .cut [0, 1, 3, 5, 6]),(5, .cut [1, 3, 4, 5, 6])]),(3, .split 2 [] [(0, .cut [0, 1, 2, 5, 6]),(1, .cut [0, 1, 2, 5, 6]),(2, .cut [0, 1, 3, 5, 6]),(3, .cut [0, 1, 4, 5, 6]),(4, .cut [0, 1, 4, 5, 6]),(5, .cut [1, 2, 3, 4, 6])]),(4, .split 2 [] [(0, .cut [1, 2, 3, 4, 6]),(1, .cut [1, 2, 3, 4, 6]),(2, .cut [1, 3, 4, 5, 6]),(3, .cut [1, 2, 3, 4, 6]),(4, .cut [1, 2, 3, 5, 6]),(5, .cut [1, 2, 3, 5, 6])])])
  decide +kernel

theorem close_3500_3_50 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1679, 1414, 2178, 3500, 3500, 3500, 3500] [1848, 2018, 2358, 3500, 3500, 3500, 3500]) r) : False := by
  have u0 : r 0 ≤ rad 1848 := (H 0).2
  have u1 : r 1 ≤ rad 2018 := (H 1).2
  have u2 : r 2 ≤ rad 2358 := (H 2).2
  have ell0 : rad 1679 ≤ r 0 := (H 0).1
  have ell1 : rad 1679 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 7) ≤ 1))
  have ell2 : rad 2178 ≤ r 2 := (H 2).1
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
end L3500K3N50

namespace L3500K3N51
def data : List (List Nat) := [[184461, 142279, 142279, 175226], [142279, 0, 330047, 298395], [142279, 330047, 0, 298395], [175226, 298395, 298395, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1848, 1848, 2178, 3500, 3500, 3500, 3500] [2018, 2018, 2358, 3500, 3500, 3500, 3500] [1, 2, 3, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1, 2] [3, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 4 [3, 0, 0, 0] [1, 2]
    (.split 1 [] [(0, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 2, 3, 4]),(3, .cut [0, 1, 2, 4, 5]),(4, .cut [0, 1, 2, 5, 6]),(5, .cut [1, 2, 3, 4, 6])]),(1, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 2, 3, 4]),(3, .cut [0, 1, 2, 4, 5]),(4, .cut [0, 1, 2, 5, 6]),(5, .cut [1, 2, 3, 4, 6])]),(2, .split 2 [] [(0, .cut [0, 1, 2, 4, 5]),(1, .cut [0, 1, 2, 4, 5]),(2, .cut [0, 1, 3, 4, 5]),(3, .cut [0, 1, 3, 4, 5]),(4, .cut [0, 1, 3, 5, 6]),(5, .cut [1, 3, 4, 5, 6])]),(3, .split 2 [] [(0, .cut [0, 1, 2, 5, 6]),(1, .cut [0, 1, 2, 5, 6]),(2, .cut [0, 1, 3, 5, 6]),(3, .cut [0, 1, 4, 5, 6]),(4, .cut [0, 1, 4, 5, 6]),(5, .cut [1, 2, 3, 4, 6])]),(4, .split 2 [] [(0, .cut [1, 2, 3, 4, 6]),(1, .cut [1, 2, 3, 4, 6]),(2, .cut [1, 3, 4, 5, 6]),(3, .cut [1, 2, 3, 4, 6]),(4, .cut [1, 2, 3, 5, 6]),(5, .cut [1, 2, 3, 5, 6])])])
  decide +kernel

theorem close_3500_3_51 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1848, 1414, 2178, 3500, 3500, 3500, 3500] [2018, 2018, 2358, 3500, 3500, 3500, 3500]) r) : False := by
  have u0 : r 0 ≤ rad 2018 := (H 0).2
  have u1 : r 1 ≤ rad 2018 := (H 1).2
  have u2 : r 2 ≤ rad 2358 := (H 2).2
  have ell0 : rad 1848 ≤ r 0 := (H 0).1
  have ell1 : rad 1848 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 7) ≤ 1))
  have ell2 : rad 2178 ≤ r 2 := (H 2).1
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
end L3500K3N51

namespace L3500K3N7
def data : List (List Nat) := [[184461, 162617, 162617, 162617], [162617, 0, 278807, 278807], [162617, 278807, 0, 278807], [162617, 278807, 278807, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [2018, 2018, 2018, 3500, 3500, 3500, 3500] [2358, 2358, 2358, 3500, 3500, 3500, 3500] [1, 2, 3, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1, 2] [3, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 4 [3, 0, 0, 0] [1, 2]
    (.split 1 [] [(0, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 2, 3, 4]),(3, .cut [0, 1, 2, 4, 5]),(4, .cut [0, 1, 2, 5, 6]),(5, .cut [1, 2, 3, 4, 6])]),(1, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 2, 3, 4]),(3, .cut [0, 1, 2, 4, 5]),(4, .cut [0, 1, 2, 5, 6]),(5, .cut [1, 2, 3, 4, 6])]),(2, .split 2 [] [(0, .cut [0, 1, 2, 4, 5]),(1, .cut [0, 1, 2, 4, 5]),(2, .cut [0, 1, 3, 4, 5]),(3, .cut [0, 1, 3, 4, 5]),(4, .cut [0, 1, 3, 5, 6]),(5, .cut [1, 3, 4, 5, 6])]),(3, .split 2 [] [(0, .cut [0, 1, 2, 5, 6]),(1, .cut [0, 1, 2, 5, 6]),(2, .cut [0, 1, 3, 5, 6]),(3, .cut [0, 1, 4, 5, 6]),(4, .cut [0, 1, 4, 5, 6]),(5, .cut [1, 2, 3, 4, 6])]),(4, .split 2 [] [(0, .cut [1, 2, 3, 4, 6]),(1, .cut [1, 2, 3, 4, 6]),(2, .cut [1, 3, 4, 5, 6]),(3, .cut [1, 2, 3, 4, 6]),(4, .cut [1, 2, 3, 5, 6]),(5, .cut [1, 2, 3, 5, 6])])])
  decide +kernel

theorem close_3500_3_7 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [2018, 1414, 1999, 3500, 3500, 3500, 3500] [2358, 2358, 2358, 3500, 3500, 3500, 3500]) r) : False := by
  have u0 : r 0 ≤ rad 2358 := (H 0).2
  have u1 : r 1 ≤ rad 2358 := (H 1).2
  have u2 : r 2 ≤ rad 2358 := (H 2).2
  have ell0 : rad 2018 ≤ r 0 := (H 0).1
  have ell1 : rad 2018 ≤ r 1 := ell0.trans (P.ru (by decide : (0:Fin 7) ≤ 1))
  have ell2 : rad 2018 ≤ r 2 := ell1.trans (P.ru (by decide : (1:Fin 7) ≤ 2))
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
end L3500K3N7

namespace L3500K3N78
def data : List (List Nat) := [[184461, 0, 101082, 175226], [0, 0, 395523, 318714], [101082, 395523, 0, 304868], [175226, 318714, 304868, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1339, 1650, 2178, 3500, 3500, 3500, 3500] [1509, 1886, 2358, 3500, 3500, 3500, 3500] [1, 2, 3, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1, 2] [3, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 4 [3, 0, 0, 0] [1, 2]
    (.split 1 [] [(0, .split 2 [] [(0, .cut [1, 2, 3]),(1, .cut [1, 2, 3]),(2, .cut [1, 2, 3]),(3, .cut [1, 2, 4]),(4, .cut [1, 2, 5]),(5, .cut [1, 2, 6])]),(1, .split 2 [] [(0, .cut [1, 2, 3]),(1, .cut [1, 2, 3]),(2, .cut [1, 2, 3]),(3, .cut [1, 2, 4]),(4, .cut [1, 2, 5]),(5, .cut [1, 2, 6])]),(2, .split 2 [] [(0, .cut [1, 2, 4]),(1, .cut [1, 2, 4]),(2, .cut [1, 3, 4]),(3, .cut [1, 3, 4]),(4, .cut [1, 3, 5]),(5, .cut [1, 3, 6])]),(3, .split 2 [] [(0, .cut [1, 2, 5]),(1, .cut [1, 2, 5]),(2, .cut [1, 3, 5]),(3, .cut [1, 4, 5]),(4, .cut [1, 4, 5]),(5, .cut [1, 4, 6])]),(4, .split 2 [] [(0, .cut [1, 2, 6]),(1, .cut [1, 2, 6]),(2, .cut [1, 3, 6]),(3, .cut [1, 4, 6]),(4, .cut [1, 5, 6]),(5, .cut [1, 5, 6])])])
  decide +kernel

theorem close_3500_3_78 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1650, 2178, 3500, 3500, 3500, 3500] [1509, 1886, 2358, 3500, 3500, 3500, 3500]) r) : False := by
  have u0 : r 0 ≤ rad 1509 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 2358 := (H 2).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1650 ≤ r 1 := (H 1).1
  have ell2 : rad 2178 ≤ r 2 := (H 2).1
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
end L3500K3N78

end A023393EarlyTrace
