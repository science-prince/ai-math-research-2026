import V815PhysicalRailLibrary

namespace A023393EarlyRadialPrefix
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorOrders V815A023393PriorTrace

private theorem threeInnerOrder (l : List Nat) (h : (List.replicate 3 (0:Nat)).Perm l) :
    ¬ Good (fun _ _ => (333334:ℤ)) 1000000 l := by
  have e := List.replicate_perm.mp h
  rw [← e]
  apply cutOK_sound (path:=[0,1,2])
  decide +kernel

theorem firstThreeLast_gt_1999 {r θ : Fin 7 → ℝ} (P : Rays r θ) : rad 1999 < r 2 := by
  by_contra! H
  let e := offset 3 7 0 (by decide)
  have Q := vertical_subset (offset_strict 3 7 0 (by decide)) P
  apply uniform_block (n:=3) (L:=1000) (H:=1999) (d:=333334) ?_ threeInnerOrder Q ?_
  · unfold MatrixOK
    decide +kernel
  · intro i
    have ih : e i ≤ (2:Fin 7) := by change 0+i.val ≤ 2; omega
    exact ⟨(by norm_num [rad]:rad 1000 ≤ 1).trans (Q.unit i),(P.ru ih).trans H⟩

namespace OneLow
def matrix : List (List Nat) := [[199990,117000],[117000,0]]
def WN (i j : Nat) : Nat := (matrix.getD i []).getD j 0
def W (i j : Nat) : ℤ := WN i j

theorem part : Part W 1000000 0 [] [1,0,0,0,0] := by
  apply V815A023393PriorGapCert.check_sound W 1000000 0 6 _ _ (.cut [1,2,3,4,5,0])
  decide +kernel

theorem no_order (l : List Nat)
    (hp : (0 :: (1 :: List.replicate 4 0) ++ []).Perm l) : ¬ Good W 1000000 l := by
  exact anchored_outer_seed W 1000000 0 1 4 [] l (by decide) hp part
end OneLow

private theorem allOuterOrder (l : List Nat) (h : (List.replicate 6 (0:Nat)).Perm l) :
    ¬ Good (fun _ _ => (199990:ℤ)) 1000000 l := by
  have e := List.replicate_perm.mp h
  rw [← e]
  apply cutOK_sound (path:=[0,1,2,3,4,5])
  decide +kernel

/-- Six of the seven antipodal pairs suffice after safe radial saturation.
The argument uses no external outer ring and all bounds are closed. -/
theorem noFourteen_at_3235 {r θ : Fin 7 → ℝ} (P : Rays r θ)
    (hr : ∀ i, r i ≤ rad 3235) : False := by
  let q : Fin 7 → ℝ := sat (rad 1999) (rad 3235) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P hr (by norm_num [rad])
  have outer (i:Fin 7) (ib : (2:Fin 7) ≤ i) : q i = rad 3235 := by
    have h := (firstThreeLast_gt_1999 P).le.trans (P.ru ib)
    exact if_pos h
  let e := offset 6 7 1 (by decide)
  have G := vertical_subset (offset_strict 6 7 1 (by decide)) Q
  by_cases h : q 1 = rad 3235
  · apply uniform_block (n:=6) (L:=3235) (H:=3235) (d:=199990) ?_ allOuterOrder G ?_
    · unfold MatrixOK
      decide +kernel
    · intro i
      have E : q (e i) = rad 3235 := by
        by_cases I : i=0
        · subst i
          have ee : e 0 = (1:Fin 7) := rfl
          rwa [ee]
        · exact outer _ (show 2 ≤ 1+i.val by omega)
      change rad 3235 ≤ q (e i) ∧ q (e i) ≤ rad 3235
      rw [E]
      exact ⟨le_rfl,le_rfl⟩
  have hL : rad 1414 ≤ q 1 := by
    by_contra! e'
    exact two_small_absurd Q (by decide : (0:Fin 7) ≠ 1)
      ((Q.ru (by decide : (0:Fin 7) ≤ 1)).trans e'.le) e'.le (by norm_num [rad])
  have hU : q 1 ≤ rad 1999 := (sat_nonouter h).le
  let B := fromTables 6 [1414,3235,3235,3235,3235,3235] [1999,3235,3235,3235,3235,3235]
    [1,0,0,0,0,0] OneLow.WN
  apply chart_excludes B ?_ ?_ G ?_
  · unfold MatrixOK
    decide +kernel
  · intro l hp
    exact OneLow.no_order l
      ((by decide : (0::(1::List.replicate 4 0)++[]).Perm (List.ofFn B.tag)).trans hp)
  · intro i
    fin_cases i
    · exact ⟨hL,hU⟩
    all_goals
      change rad 3235 ≤ q (e _) ∧ q (e _) ≤ rad 3235
      rw [outer _ (by decide)]
      exact ⟨le_rfl,le_rfl⟩

theorem lowest_cut_geometric {r θ : Fin 14 → ℝ} (P : Rays r θ) (H : r 6 ≤ rad 3235) : False := by
  let e := offset 7 14 0 (by decide)
  have Q := vertical_subset (offset_strict 7 14 0 (by decide)) P
  apply noFourteen_at_3235 Q
  intro i
  have I : e i ≤ (6:Fin 14) := by change 0+i.val ≤ 6; omega
  exact (P.ru I).trans H

end A023393EarlyRadialPrefix
#print axioms A023393EarlyRadialPrefix.firstThreeLast_gt_1999
#print axioms A023393EarlyRadialPrefix.noFourteen_at_3235
#print axioms A023393EarlyRadialPrefix.lowest_cut_geometric

