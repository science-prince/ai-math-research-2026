import V837Cover3330K2
import V837Cover3330K3
import V837Cover3500K3

namespace A023393EarlyTrace
open V815A023393PriorProjectionSmall V815A023393PriorM5 V815A023393PriorTrace V815A023393PriorOrders
open A023393EarlyRadialPrefix

private theorem second_lo1414 {r θ : Fin 7 → ℝ} (P : Rays r θ) : rad 1414 ≤ r 1 := by
  by_contra! R
  exact two_small_absurd P (by decide : (0:Fin 7) ≠ 1)
    ((P.ru (by decide : (0:Fin 7) ≤ 1)).trans R.le) R.le (by norm_num [rad])

private theorem fourth_gt2586 {r θ : Fin 7 → ℝ} (P : Rays r θ) : rad 2586 < r 3 := by
  by_contra! H
  let i := offset 4 7 0 (by decide)
  apply V815A023393PriorProjectionThresholds.no8 (vertical_subset (offset_strict 4 7 0 (by decide)) P)
  intro j
  have J : i j ≤ (3:Fin 7) := by change 0+j.val ≤ 3; omega
  exact (P.ru J).trans H

private theorem outerOrder3330 (w : List Nat) (p : (List.replicate 6 (0:Nat)).Perm w) :
    ¬ Good (fun _ _ => (194173:ℤ)) 1000000 w := by
  have e := List.replicate_perm.mp p
  rw [← e]
  apply cutOK_sound (path:=[0,1,2,3,4,5])
  decide +kernel

private theorem sixOuter3330 {r θ : Fin 7 → ℝ} (P : Rays r θ)
    (E : ∀ i : Fin 7, 1 ≤ i → r i = rad 3330) : False := by
  let g := offset 6 7 1 (by decide)
  have Q := vertical_subset (offset_strict 6 7 1 (by decide)) P
  apply uniform_block (n:=6) (L:=3330) (H:=3330) (d:=194173) ?_ outerOrder3330 Q ?_
  · unfold MatrixOK
    decide +kernel
  · intro i
    have H : (1:Fin 7) ≤ g i := by change 1 ≤ 1+i.val; omega
    change rad 3330 ≤ r (g i) ∧ r (g i) ≤ rad 3330
    rw [E _ H]
    exact ⟨le_rfl,le_rfl⟩

private theorem outerOrder3500 (w : List Nat) (p : (List.replicate 6 (0:Nat)).Perm w) :
    ¬ Good (fun _ _ => (184461:ℤ)) 1000000 w := by
  have e := List.replicate_perm.mp p
  rw [← e]
  apply cutOK_sound (path:=[0,1,2,3,4,5])
  decide +kernel

private theorem sixOuter3500 {r θ : Fin 7 → ℝ} (P : Rays r θ)
    (E : ∀ i : Fin 7, 1 ≤ i → r i = rad 3500) : False := by
  let g := offset 6 7 1 (by decide)
  have Q := vertical_subset (offset_strict 6 7 1 (by decide)) P
  apply uniform_block (n:=6) (L:=3500) (H:=3500) (d:=184461) ?_ outerOrder3500 Q ?_
  · unfold MatrixOK
    decide +kernel
  · intro i
    have H : (1:Fin 7) ≤ g i := by change 1 ≤ 1+i.val; omega
    change rad 3500 ≤ r (g i) ∧ r (g i) ≤ rad 3500
    rw [E _ H]
    exact ⟨le_rfl,le_rfl⟩


theorem noFourteen_at_3330 {r θ : Fin 7 → ℝ} (P : Rays r θ)
    (R : ∀ i, r i ≤ rad 3330) : False := by
  let q := sat (rad 2129) (rad 3330) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P R (by norm_num [rad])
  have oat (i : Fin 7) (H : rad 2129 ≤ r i) : q i = rad 3330 := if_pos H
  have low (i : Fin 7) (H : r i < rad 2129) : q i = r i := if_neg (not_le_of_gt H)
  by_cases H1 : rad 2129 ≤ r 1
  · exact sixOuter3330 Q (fun i I=>oat i (H1.trans (P.ru I)))
  have L1 : r 1 < rad 2129 := lt_of_not_ge H1
  have L0 := ((P.ru (by decide : (0:Fin 7) ≤ 1))).trans_lt L1
  by_cases H2 : rad 2129 ≤ r 2
  · have O (i : Fin 7) (I : 2 ≤ i) : q i=rad 3330 := oat i (H2.trans (P.ru I))
    apply whole_3330_2 Q
    intro i
    fin_cases i
    · exact ⟨(by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit 0), by change q (0:Fin 7) ≤ rad 2129; rw [low 0 L0]; exact L0.le⟩
    · exact ⟨second_lo1414 Q, by change q (1:Fin 7) ≤ rad 2129; rw [low 1 L1]; exact L1.le⟩
    all_goals
      rw [O _ (by decide)]
      exact ⟨le_rfl,le_rfl⟩
  have L2 : r 2 < rad 2129 := lt_of_not_ge H2
  have J : rad 2129 ≤ r 3 := (by norm_num [rad] : rad 2129 ≤ rad 2586).trans (fourth_gt2586 P).le
  have O (i : Fin 7) (I : 3 ≤ i) : q i=rad 3330 := oat i (J.trans (P.ru I))
  apply whole_3330_3 Q
  intro i
  fin_cases i
  · exact ⟨(by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit 0), by change q (0:Fin 7) ≤ rad 2129; rw [low 0 L0]; exact L0.le⟩
  · exact ⟨second_lo1414 Q, by change q (1:Fin 7) ≤ rad 2129; rw [low 1 L1]; exact L1.le⟩
  · exact ⟨(firstThreeLast_gt_1999 Q).le, by change q (2:Fin 7) ≤ rad 2129; rw [low 2 L2]; exact L2.le⟩
  all_goals
    rw [O _ (by decide)]
    exact ⟨le_rfl,le_rfl⟩

theorem exactlyTwoLow3500 {r θ : Fin 7 → ℝ} (P : Rays r θ)
    (R : ∀ i, r i ≤ rad 3500) : r 1 < rad 2358 ∧ rad 2358 ≤ r 2 := by
  let q := sat (rad 2358) (rad 3500) ∘ r
  have Q : Rays q θ := continuously_sorted_sat P R (by norm_num [rad])
  have oat (i : Fin 7) (H : rad 2358 ≤ r i) : q i = rad 3500 := if_pos H
  have low (i : Fin 7) (H : r i < rad 2358) : q i = r i := if_neg (not_le_of_gt H)
  have H1 : r 1 < rad 2358 := by
    by_contra! H
    exact sixOuter3500 Q (fun i I=>oat i (H.trans (P.ru I)))
  refine ⟨H1,?_⟩
  by_contra! L2
  have L0 := ((P.ru (by decide : (0:Fin 7) ≤ 1))).trans_lt H1
  have J : rad 2358 ≤ r 3 := (by norm_num [rad] : rad 2358 ≤ rad 2586).trans (fourth_gt2586 P).le
  have O (i : Fin 7) (I : 3 ≤ i) : q i=rad 3500 := oat i (J.trans (P.ru I))
  apply whole_3500_3 Q
  intro i
  fin_cases i
  · exact ⟨(by norm_num [rad] : rad 1000 ≤ 1).trans (Q.unit 0), by change q (0:Fin 7) ≤ rad 2358; rw [low 0 L0]; exact L0.le⟩
  · exact ⟨second_lo1414 Q, by change q (1:Fin 7) ≤ rad 2358; rw [low 1 H1]; exact H1.le⟩
  · exact ⟨(firstThreeLast_gt_1999 Q).le, by change q (2:Fin 7) ≤ rad 2358; rw [low 2 L2]; exact L2.le⟩
  all_goals
    rw [O _ (by decide)]
    exact ⟨le_rfl,le_rfl⟩

theorem exact_lowest_band_restrictions {r θ : Fin 14 → ℝ} (P : Rays r θ)
    (H : r 6 < rad 3500) : rad 3330 < r 6 ∧ r 1 < rad 2358 ∧ rad 2358 ≤ r 2 := by
  let i := offset 7 14 0 (by decide)
  have Q := vertical_subset (offset_strict 7 14 0 (by decide)) P
  have b (j : Fin 7) : i j ≤ (6:Fin 14) := by change 0+j.val ≤ 6; omega
  have E : (r ∘ i) 1 < rad 2358 ∧ rad 2358 ≤ (r ∘ i) 2 :=
    exactlyTwoLow3500 Q (fun j=>(P.ru (b j)).trans H.le)
  have C : rad 3330 < r 6 := by
    by_contra! R
    exact noFourteen_at_3330 Q (fun j=>(P.ru (b j)).trans R)
  exact ⟨C,E⟩

end A023393EarlyTrace
#print axioms A023393EarlyTrace.noFourteen_at_3330
#print axioms A023393EarlyTrace.exactlyTwoLow3500
#print axioms A023393EarlyTrace.exact_lowest_band_restrictions
