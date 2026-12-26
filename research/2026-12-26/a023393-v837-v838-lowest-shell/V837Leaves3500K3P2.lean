import V837EarlyBase

namespace A023393EarlyTrace
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorOrders V815A023393PriorTrace

namespace L3500K3N38
def data : List (List Nat) := [[184461, 0, 101082, 160761], [0, 0, 377550, 338029], [101082, 377550, 0, 324619], [160761, 338029, 324619, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1339, 1650, 1999, 3500, 3500, 3500, 3500] [1679, 1886, 2178, 3500, 3500, 3500, 3500] [1, 2, 3, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1, 2] [3, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 4 [3, 0, 0, 0] [1, 2]
    (.split 1 [] [(0, .split 2 [] [(0, .cut [1, 2, 3]),(1, .cut [1, 2, 3]),(2, .cut [1, 2, 3]),(3, .cut [1, 2, 4]),(4, .cut [1, 2, 5]),(5, .cut [1, 2, 6])]),(1, .split 2 [] [(0, .cut [1, 2, 3]),(1, .cut [1, 2, 3]),(2, .cut [1, 2, 3]),(3, .cut [1, 2, 4]),(4, .cut [1, 2, 5]),(5, .cut [1, 2, 6])]),(2, .split 2 [] [(0, .cut [1, 2, 4]),(1, .cut [1, 2, 4]),(2, .cut [1, 3, 4]),(3, .cut [1, 3, 4]),(4, .cut [1, 3, 5]),(5, .cut [1, 3, 6])]),(3, .split 2 [] [(0, .cut [1, 2, 5]),(1, .cut [1, 2, 5]),(2, .cut [1, 3, 5]),(3, .cut [1, 4, 5]),(4, .cut [1, 4, 5]),(5, .cut [1, 4, 6])]),(4, .split 2 [] [(0, .cut [1, 2, 6]),(1, .cut [1, 2, 6]),(2, .cut [1, 3, 6]),(3, .cut [1, 4, 6]),(4, .cut [1, 5, 6]),(5, .cut [1, 5, 6])])])
  decide +kernel

theorem close_3500_3_38 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1650, 1999, 3500, 3500, 3500, 3500] [1679, 1886, 2178, 3500, 3500, 3500, 3500]) r) : False := by
  have u0 : r 0 ≤ rad 1679 := (H 0).2
  have u1 : r 1 ≤ rad 1886 := (H 1).2
  have u2 : r 2 ≤ rad 2178 := (H 2).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1650 ≤ r 1 := (H 1).1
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
end L3500K3N38

namespace L3500K3N40
def data : List (List Nat) := [[184461, 0, 147649, 160761], [0, 0, 367593, 356763], [147649, 367593, 0, 307864], [160761, 356763, 307864, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1000, 1886, 1999, 3500, 3500, 3500, 3500] [1339, 2122, 2178, 3500, 3500, 3500, 3500] [1, 2, 3, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1, 2] [3, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 4 [3, 0, 0, 0] [1, 2]
    (.split 1 [] [(0, .split 2 [] [(0, .cut [1, 2, 3]),(1, .cut [1, 2, 3]),(2, .cut [1, 2, 3]),(3, .cut [1, 2, 4]),(4, .cut [1, 2, 5]),(5, .cut [1, 2, 6])]),(1, .split 2 [] [(0, .cut [1, 2, 3]),(1, .cut [1, 2, 3]),(2, .cut [1, 2, 3]),(3, .cut [1, 2, 4]),(4, .cut [1, 2, 5]),(5, .cut [1, 2, 6])]),(2, .split 2 [] [(0, .cut [1, 2, 4]),(1, .cut [1, 2, 4]),(2, .cut [1, 3, 4]),(3, .cut [1, 3, 4]),(4, .cut [1, 3, 5]),(5, .cut [1, 3, 6])]),(3, .split 2 [] [(0, .cut [1, 2, 5]),(1, .cut [1, 2, 5]),(2, .cut [1, 3, 5]),(3, .cut [1, 4, 5]),(4, .cut [1, 4, 5]),(5, .cut [1, 4, 6])]),(4, .split 2 [] [(0, .cut [1, 2, 6]),(1, .cut [1, 2, 6]),(2, .cut [1, 3, 6]),(3, .cut [1, 4, 6]),(4, .cut [1, 5, 6]),(5, .cut [1, 5, 6])])])
  decide +kernel

theorem close_3500_3_40 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1886, 1999, 3500, 3500, 3500, 3500] [1339, 2122, 2178, 3500, 3500, 3500, 3500]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 2122 := (H 1).2
  have u2 : r 2 ≤ rad 2178 := (H 2).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 1886 ≤ r 1 := (H 1).1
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
end L3500K3N40

namespace L3500K3N41
def data : List (List Nat) := [[184461, 0, 147649, 175226], [0, 0, 367593, 317329], [147649, 367593, 0, 292824], [175226, 317329, 292824, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1000, 1886, 2178, 3500, 3500, 3500, 3500] [1339, 2122, 2358, 3500, 3500, 3500, 3500] [1, 2, 3, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1, 2] [3, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 4 [3, 0, 0, 0] [1, 2]
    (.split 1 [] [(0, .split 2 [] [(0, .cut [0, 1, 2, 3]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 2, 3, 4, 5]),(3, .cut [1, 2, 3, 4]),(4, .cut [1, 2, 3, 5]),(5, .cut [1, 2, 3, 6])]),(1, .split 2 [] [(0, .cut [0, 1, 2, 3, 4, 5]),(1, .cut [0, 1, 2, 3, 4]),(2, .cut [0, 1, 2, 3]),(3, .cut [0, 1, 2, 4]),(4, .cut [0, 1, 2, 5]),(5, .cut [0, 1, 2, 6])]),(2, .split 2 [] [(0, .cut [0, 1, 2, 3, 5, 6]),(1, .cut [0, 1, 2, 4, 5]),(2, .cut [1, 2, 3, 4]),(3, .cut [0, 1, 3, 4]),(4, .cut [0, 1, 3, 5]),(5, .cut [0, 1, 3, 6])]),(3, .split 2 [] [(0, .cut [1, 2, 3, 4, 5]),(1, .cut [0, 1, 2, 5, 6]),(2, .cut [1, 2, 3, 5]),(3, .cut [1, 2, 4, 5]),(4, .cut [0, 1, 4, 5]),(5, .cut [0, 1, 4, 6])]),(4, .split 2 [] [(0, .cut [1, 2, 3, 4, 6]),(1, .cut [0, 1, 2, 3, 4, 5]),(2, .cut [1, 2, 3, 6]),(3, .cut [1, 2, 4, 6]),(4, .cut [1, 2, 5, 6]),(5, .cut [0, 1, 5, 6])])])
  decide +kernel

theorem close_3500_3_41 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1000, 1886, 2178, 3500, 3500, 3500, 3500] [1339, 2122, 2358, 3500, 3500, 3500, 3500]) r) : False := by
  have u0 : r 0 ≤ rad 1339 := (H 0).2
  have u1 : r 1 ≤ rad 2122 := (H 1).2
  have u2 : r 2 ≤ rad 2358 := (H 2).2
  have ell0 : rad 1000 ≤ r 0 := (H 0).1
  have ell1 : rad 1886 ≤ r 1 := (H 1).1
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
end L3500K3N41

namespace L3500K3N45
def data : List (List Nat) := [[184461, 0, 147649, 175226], [0, 0, 345608, 313452], [147649, 345608, 0, 292824], [175226, 313452, 292824, 0]]
def WN (i j : Nat) : Nat := (data.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j
def C : Chart 7 := fromTables 7 [1339, 1886, 2178, 3500, 3500, 3500, 3500] [1679, 2122, 2358, 3500, 3500, 3500, 3500] [1, 2, 3, 0, 0, 0, 0] WN
theorem part : Part W 1000000 0 [1, 2] [3, 0, 0, 0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 4 [3, 0, 0, 0] [1, 2]
    (.split 1 [] [(0, .split 2 [] [(0, .cut [0, 1, 2, 3, 4]),(1, .cut [0, 1, 2, 3, 4, 5]),(2, .cut [0, 1, 2, 3, 4, 5]),(3, .cut [0, 1, 2, 3, 5, 6]),(4, .cut [1, 2, 3, 4, 5]),(5, .cut [1, 2, 3, 4, 6])]),(1, .split 2 [] [(0, .cut [0, 1, 2, 3, 4, 5]),(1, .cut [0, 1, 2, 3, 4, 5]),(2, .cut [0, 1, 2, 3, 4]),(3, .cut [0, 1, 2, 4, 5]),(4, .cut [0, 1, 2, 5, 6]),(5, .cut [0, 1, 2, 3, 4, 5])]),(2, .split 2 [] [(0, .cut [0, 1, 2, 3, 5, 6]),(1, .cut [0, 1, 2, 3, 5, 6]),(2, .cut [0, 1, 2, 3, 4, 5]),(3, .cut [0, 1, 3, 4, 5]),(4, .cut [0, 1, 3, 5, 6]),(5, .cut [0, 1, 2, 4, 5, 6])]),(3, .split 2 [] [(0, .cut [0, 1, 2, 3, 4, 6]),(1, .cut [0, 1, 2, 3, 4, 6]),(2, .cut [0, 1, 2, 3, 4, 6]),(3, .cut [1, 2, 3, 4, 5]),(4, .cut [0, 1, 4, 5, 6]),(5, .cut [0, 1, 2, 3, 4, 6])]),(4, .split 2 [] [(0, .cut [0, 1, 2, 3, 4, 5]),(1, .cut [0, 1, 2, 3, 4, 5]),(2, .cut [0, 1, 2, 3, 4, 5]),(3, .cut [1, 2, 3, 4, 6]),(4, .cut [1, 2, 3, 5, 6]),(5, .cut [0, 1, 2, 3, 4, 6])])])
  decide +kernel

theorem close_3500_3_45 {r θ : Fin 7 → ℝ} (P : Rays r θ) (H : Within (mkBox [1339, 1886, 2178, 3500, 3500, 3500, 3500] [1679, 2122, 2358, 3500, 3500, 3500, 3500]) r) : False := by
  have u0 : r 0 ≤ rad 1679 := (H 0).2
  have u1 : r 1 ≤ rad 2122 := (H 1).2
  have u2 : r 2 ≤ rad 2358 := (H 2).2
  have ell0 : rad 1339 ≤ r 0 := (H 0).1
  have ell1 : rad 1886 ≤ r 1 := (H 1).1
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
end L3500K3N45

end A023393EarlyTrace
