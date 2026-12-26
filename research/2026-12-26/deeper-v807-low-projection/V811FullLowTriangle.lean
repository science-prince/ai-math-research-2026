import V810Cells0
import V810Cells1
import V810Cells2
import V810Cells3
import V810Cells4
import V810Cells5
import V810Cells6
namespace A023393LowProjection
open Set
noncomputable section

def allRows : List Row := fullRows0 ++ fullRows1 ++ fullRows2 ++ fullRows3 ++ fullRows4 ++ fullRows5 ++ fullRows6

theorem all_rows_ready : allRows.all fullRowOK=true := by
  simp [allRows,fullRows0_checked,fullRows1_checked,fullRows2_checked,fullRows3_checked,
    fullRows4_checked,fullRows5_checked,fullRows6_checked]

def lowEnd (i : Fin 14) : Nat := 1420+40*i.val
def highEnd (i : Fin 14) : Nat := if i=13 then 1960 else 1460+40*i.val

theorem low_grid_choice {x : ℝ} (L : (1420:ℝ)≤x) (U : x≤1960) :
    ∃ i : Fin 14, (lowEnd i:ℝ)≤x ∧ x≤(highEnd i:ℝ) ∧
      ∀ j : Fin 14,i<j → x<(lowEnd j:ℝ) := by
  classical
  let S := (Finset.univ : Finset (Fin 14)).filter (fun j => (lowEnd j:ℝ)≤x)
  have E : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by norm_num [lowEnd]; exact L⟩⟩
  let i : Fin 14 := S.max' E
  have I : i∈S := Finset.max'_mem S E
  have hI : (lowEnd i:ℝ)≤x := (Finset.mem_filter.mp I).2
  have N (j : Fin 14) (ij : i<j) : x<(lowEnd j:ℝ) := by
    by_contra! F
    have J : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ j,F⟩
    exact (not_le_of_gt ij) (Finset.le_max' S j J)
  refine ⟨i,hI,?_,N⟩
  by_cases r:i=13
  · simpa only [highEnd,if_pos r,Nat.cast_ofNat] using U
  · have hi : i.val<13 := by
      have B := i.isLt
      have J : i.val≠13 := fun h => r (Fin.ext h)
      omega
    let j : Fin 14 := ⟨i.val+1,by omega⟩
    have jv : i<j := by change i.val < i.val+1; omega
    have R : highEnd i=lowEnd j := by
      simp only [highEnd,lowEnd,if_neg r,j]
      omega
    exact R.symm ▸ (N j jv).le

def fits (i j : Fin 14) (r : Row) : Bool :=
  decide (r.aLo=lowEnd i ∧ r.aHi=highEnd i ∧ r.bLo=lowEnd j ∧ r.bHi=highEnd j)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 18000000 in
theorem every_ordered_row_exists :
    ∀ (i j : Fin 14),i≤j → (allRows.any (fits i j))=true := by decide +kernel

theorem smaller_lt_1420 {m θ : Nat→ℝ} (P : Projection m θ)
    (W : media.Pairwise (fun i j=>θ i≤θ j)) (Z : θ 6=0) : m 0<1420 := by
  by_contra! E
  obtain ⟨i,aI,bI,N⟩ := low_grid_choice E (P.lowOrder.trans P.lowHi)
  obtain ⟨j,aJ,bJ,V⟩ := low_grid_choice (E.trans P.lowOrder) P.lowHi
  have K : i≤j := by
    by_contra! h
    exact (not_lt_of_ge (aI.trans P.lowOrder)) (V i h)
  obtain ⟨r,H,G⟩ := List.any_eq_true.mp (every_ordered_row_exists i j K)
  obtain ⟨A,U,B,C⟩ : r.aLo=lowEnd i ∧ r.aHi=highEnd i ∧ r.bLo=lowEnd j ∧ r.bHi=highEnd j :=
    of_decide_eq_true G
  have RR : region r m := by
    unfold region
    rw [A,U,B,C]
    exact ⟨⟨aI,bI⟩,⟨aJ,bJ⟩⟩
  exact real_row_absurd P (List.all_eq_true.mp all_rows_ready r H) RR W Z

end
end A023393LowProjection
#print axioms A023393LowProjection.low_grid_choice
#print axioms A023393LowProjection.every_ordered_row_exists
#print axioms A023393LowProjection.smaller_lt_1420
