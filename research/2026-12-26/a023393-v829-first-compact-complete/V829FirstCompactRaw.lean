import V829FirstCompactCover
import V821MiddlePhysical

namespace A023393OriginalFirstCompact
open Set
open V815A023393PriorProjectionSmall V815A023393M5 V815A023393CertifiedHighAngles
open V815A023393ActualOuterChain V815A023393HighestPrefixRails V815A023393R2PhysicalChart
open V815A023393OrdinaryHighActualArcs V815A023393OrdinaryShapeExtraction V815A023393PhysicalOrdinaryFrame
open V815A023393ActualShapeAddress V815A023393SortedAtlas
open A023393OriginalFirstBand A023393FirstPhysicalJoin A023393OuterChartRealization
noncomputable section
open A023393CoarseInventory A023393LowProjection A023393LiteralCover
theorem compact_high_frame_excluded {m θ : Nat → ℝ} (G : Physical m θ) (R : RadialPremises m) (s : Fin 18)
    (C : media.Pairwise (fun a b=>θ (rank s a) ≤ θ (rank s b)))
    (O : (phaseAt (phaseCase s false)).outerOrder.Pairwise (fun a b=>θ a ≤ θ b)) : False := by
  have U := relabeled_projection G R s
  have F := A023393MiddlePhysical.reflection_fix s
  have A : (θ ∘ rank s) 6=0 := by simpa only [Function.comp_apply,F.2.2] using G.anchor
  have X : (1000:ℝ) ≤ (m ∘ rank s) 0 := by simpa only [Function.comp_apply,F.1] using R.unit
  have ⟨lo,hi,hor⟩ := only_two_exact_seams U C A X
  have Y : (1414:ℝ) ≤ m 1 := by simpa only [Function.comp_apply,F.2.1] using larger_ge_1414 U
  have E : m 0 ≤ 1420 := by simpa only [Function.comp_apply,F.1] using lo.le
  have J : m 1 ≤ 1850 := by simpa only [Function.comp_apply,F.2.1] using hi.le
  have D : InBox broadFirstCompact (fun i=>m i.val) := by
    intro i
    fin_cases i
    · exact ⟨R.unit,E⟩
    · exact ⟨Y,J⟩
    · exact R.mid2
    · exact R.mid3
    · exact R.mid4
    · exact R.mid5
    · exact R.high
  rcases hor with l | u
  · exact all_first_poses (phaseCase s false) ⟨D,G.equalOuter,G.positive,G.θRange,G.ordered,G.separated,early_phase_matches l,O⟩
  · have o' : (phaseAt (phaseCase s true)).outerOrder.Pairwise (fun a b=>θ a ≤ θ b) := by
      rwa [outer_layout_same s]
    exact all_first_poses (phaseCase s true) ⟨D,G.equalOuter,G.positive,G.θRange,G.ordered,G.separated,late_phase_matches u,o'⟩

private theorem scale_from_lower {x : ℝ} {n : Nat} (H : rad n ≤ x) : (n:ℝ) ≤ 1000*x := by
  unfold rad at H
  linarith

private theorem scale_from_upper {x : ℝ} {n : Nat} (H : x ≤ rad n) : 1000*x ≤ (n:ℝ) := by
  unfold rad at H
  linarith


/-- The closed first radial band, for arbitrary physical antipodal rays.
The chart, cuts, every coordinate rail, and both possible placements of the
two low radii are derived from the original hypotheses. -/
theorem physical_first_compact_band {r θ : Fin 14 → ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013)
    (R₆ : rad 3740 ≤ r 6 ∧ r 6 ≤ rad 3785) : False := by
  let b : Fin 3 := 0
  have B₆ : rad (bandLo b) ≤ r 6 ∧ r 6 ≤ rad (bandHi b) := R₆
  have U₆ : r 6 ≤ rad 3796 := R₆.2.trans (by norm_num [rad])
  have PFX := V815A023393PriorLowSeven.prefix_lower_normalized P
  let φ₀ := θrotate θ
  have P₀ : Rays r φ₀ := rotate_rays P
  have Z₀ : φ₀ 6=0 := V815A023393ProjectiveNormalize.rotate_anchor (θ 6)
  have U₅ : r 5 ≤ rad (radius5Cap b) :=
    (fifth_radius_cap P₀ outerRadius Z₀ b B₆ PFX.2.2).le
  have U₁ : r 1 ≤ rad 1960 := (first_low_upper P₀ b B₆ U₅).le
  have L₂ : rad 2193 ≤ r 2 := (second_index_lower P₀ b U₁ PFX.1 U₅ B₆.2).le
  have L₃ : rad 2635 ≤ r 3 := third_index_tight P₀ U₁ L₂
  have U₅b : r 5 ≤ rad 3195 := U₅
  obtain ⟨φ,A,Z,Rfl⟩ := normalize_ordinaries P L₂ U₅b U₆
  obtain ⟨e,S,F⟩ := sorted_phase_chain A outerRadius Z b B₆
  have Hmark : tick 114006 ≤ tick (V815A023393SaturatedFrameRails.marks b) :=
    tick_mono (by decide +kernel)
  obtain ⟨C⟩ := find_slots A Z S F Hmark L₂ U₅b U₆
  let out := outIndex e
  have T := frame_on_true_cuts A Z e F C
  have O : ∀ i ≤ 6,7 ≤ out i := fun i _=>out_saturated e i
  have UP := global_neighbor_upper A outerRadius C out T O b L₂ U₅ B₆
  have ISO := marked_radius_isolated A outerRadius C out T O b L₂ U₅ PFX.2.2 B₆
  obtain ⟨s,SH⟩ := exact_shape_address C (reflected_order C Rfl) ISO
  have U₂ : r 2 ≤ rad 3034 := UP.1.le
  have U₃ : r 3 ≤ rad 3107 := UP.2.le
  have U₄ : r 4 ≤ rad 3195 := (P.ru (show (4:Fin 14) ≤ 5 by decide)).trans U₅b
  have R : RadialPremises (milli e r) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · change (1000:ℝ) ≤ 1000*r 0
      linarith only [P.unit 0]
    · exact scale_from_upper U₁
    · exact ⟨scale_from_lower L₂,scale_from_upper U₂⟩
    · exact ⟨scale_from_lower L₃,scale_from_upper U₃⟩
    · exact ⟨scale_from_lower PFX.2.1,scale_from_upper U₄⟩
    · exact ⟨scale_from_lower PFX.2.2,scale_from_upper U₅b⟩
    · exact ⟨scale_from_lower R₆.1,scale_from_upper R₆.2⟩
  have G := normalized_physical A e outerRadius Z
  have W (i : Fin 4) : localPhase e φ (bookLabel s i)=φ (ordinaryIndex (C.order i)) := by
    unfold localPhase
    rw [matching_labels C s SH i,index_zero_to_six]
    exact ((ordinary_index_range (C.order i)).2.trans_lt (by decide : (5:Fin 14) < 7))
  have IM : Monotone (fun i : Fin 4=>localPhase e φ (bookLabel s i)) := by
    intro i j ij
    change localPhase e φ (bookLabel s i) ≤ localPhase e φ (bookLabel s j)
    rw [W i,W j]
    exact C.phaseOrder ij
  have OM : Monotone (fun i : Fin 7=>localPhase e φ (7+i.val)) := by
    intro i j ij
    change localPhase e φ (7+i.val) ≤ localPhase e φ (7+j.val)
    rw [phase_outer e φ i,phase_outer e φ j]
    exact S ij
  have HB (i : Fin 4) :
      localPhase e φ (7+(bookSlot s i).castSucc.val) ≤ localPhase e φ (bookLabel s i) ∧
        localPhase e φ (bookLabel s i) ≤ localPhase e φ (7+(bookSlot s i).succ.val) := by
    rw [matching_slots C s SH i,phase_outer,phase_outer,W]
    exact C.bounds i
  exact compact_high_frame_excluded G R s (inner_media_order IM)
    (realized_outer_chart G.anchor (fun i=>(G.θRange i).1) IM OM HB)

end
end A023393OriginalFirstCompact
#print axioms A023393OriginalFirstCompact.compact_high_frame_excluded
#print axioms A023393OriginalFirstCompact.physical_first_compact_band
