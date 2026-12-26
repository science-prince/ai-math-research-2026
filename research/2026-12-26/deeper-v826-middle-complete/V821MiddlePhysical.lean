import V817RawPhysicalFirstBand
import V820CompactCore

namespace A023393MiddlePhysical
open Set A023393OriginalFirstBand A023393FirstPhysicalJoin A023393OuterChartRealization
open A023393LiteralCover A023393CoarseCycles A023393CoarseInventory A023393LowProjection
open V815A023393PriorProjectionSmall V815A023393M5 V815A023393CertifiedHighAngles
open V815A023393ActualOuterChain V815A023393HighestPrefixRails V815A023393R2PhysicalChart
open V815A023393OrdinaryHighActualArcs V815A023393OrdinaryShapeExtraction V815A023393PhysicalOrdinaryFrame
open V815A023393ActualShapeAddress V815A023393SortedAtlas
noncomputable section

def broadMiddle : RadiusBox := fromArrays #[1000,1414,2193,2635,2828,3113,3785]
  #[1420,1850,3031,3090,3183,3183,3793]

theorem reflection_fix : ∀ s : Fin 18,rank s 0=0 ∧ rank s 1=1 ∧ rank s 6=6 := by decide +kernel

theorem reflection_range : ∀ (s : Fin 18) (i : Fin 7),rank s i.val < 7 := by decide +kernel

theorem medial_reflection_range : ∀ (s : Fin 18) (i : Fin 7),2 ≤ i.val → i.val < 6 →
    2 ≤ rank s i.val ∧ rank s i.val < 6 := by decide +kernel

theorem reflection_injective : ∀ (s : Fin 18) (i j : Fin 7),i≠j → rank s i.val≠rank s j.val :=
  by decide +kernel

theorem project_middle {m θ : Nat → ℝ} (G : Physical m θ)
    (a : m 1 ≤ 1960) (l : 2193 ≤ m 2) (u : m 5 ≤ 3183) (v : m 6 ≤ 3793)
    (s : Fin 18) : Projection (m ∘ rank s) (θ ∘ rank s) := by
  have F := reflection_fix s
  refine ⟨fun i=>G.positive _,fun i=>G.θRange _,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,F.1,F.2.1] using G.ordered (show (0:Nat) ≤ 1 by decide)
  · simpa only [Function.comp_apply,F.2.1] using a
  · intro i L U
    have j := medial_reflection_range s ⟨i,by omega⟩ L U
    exact ⟨(by norm_num : (2000:ℝ) ≤ 2193).trans (l.trans (G.ordered j.1)),
      (G.ordered (Nat.le_of_lt_succ j.2)).trans (u.trans (by norm_num))⟩
  · intro i L U
    have j := medial_reflection_range s ⟨i,by omega⟩ L U
    simpa only [Function.comp_apply,F.2.2] using G.ordered (Nat.le_of_lt j.2)
  · simpa only [Function.comp_apply,F.2.2] using v.trans (by norm_num : (3793:ℝ) ≤ 3796)
  · intro i j I J N
    exact G.separated _ _ ((reflection_range s ⟨i,I⟩).trans (by decide))
      ((reflection_range s ⟨j,J⟩).trans (by decide))
      (reflection_injective s ⟨i,I⟩ ⟨j,J⟩ (fun E=>N (congrArg Fin.val E)))

private theorem scaled_lower {x : ℝ} {n : Nat} (H : rad n ≤ x) : (n:ℝ) ≤ 1000*x := by
  unfold rad at H
  linarith

private theorem scaled_upper {x : ℝ} {n : Nat} (H : x ≤ rad n) : 1000*x ≤ (n:ℝ) := by
  unfold rad at H
  linarith

/-- Middle physical band: derive every starting rail and a genuine chart,
without assuming a particular low-placement or phase orientation. -/
theorem middle_physics_yields_pose {r θ : Fin 14 → ℝ} (P : Rays r θ)
    (outerRadius : ∀ i : Fin 14,7 ≤ i → r i=rad 5013)
    (R₆ : rad 3785 ≤ r 6 ∧ r 6 ≤ rad 3793) :
    ∃ (q : Fin 36) (m φ : Nat → ℝ),Pose broadMiddle (phaseAt q) m φ := by
  let b : Fin 3 := 1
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
  have U₅a : r 5 ≤ rad 3183 := U₅
  have U₅b : r 5 ≤ rad 3195 := U₅a.trans (by norm_num [rad])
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
  have U₂ : r 2 ≤ rad 3031 := UP.1.le
  have U₃ : r 3 ≤ rad 3090 := UP.2.le
  have U₄ : r 4 ≤ rad 3183 := (P.ru (show (4:Fin 14) ≤ 5 by decide)).trans U₅a
  have G := normalized_physical A e outerRadius Z
  let m := milli e r
  let a := localPhase e φ
  have W (i : Fin 4) : a (bookLabel s i)=φ (ordinaryIndex (C.order i)) := by
    unfold a localPhase
    rw [matching_labels C s SH i,index_zero_to_six]
    exact ((ordinary_index_range (C.order i)).2.trans_lt (by decide : (5:Fin 14) < 7))
  have IM : Monotone (fun i : Fin 4=>a (bookLabel s i)) := by
    intro i j ij
    change a (bookLabel s i) ≤ a (bookLabel s j)
    rw [W i,W j]
    exact C.phaseOrder ij
  have OM : Monotone (fun i : Fin 7=>a (7+i.val)) := by
    intro i j ij
    change localPhase e φ (7+i.val) ≤ localPhase e φ (7+j.val)
    rw [phase_outer e φ i,phase_outer e φ j]
    exact S ij
  have HB (i : Fin 4) :
      a (7+(bookSlot s i).castSucc.val) ≤ a (bookLabel s i) ∧
        a (bookLabel s i) ≤ a (7+(bookSlot s i).succ.val) := by
    change localPhase e φ (7+(bookSlot s i).castSucc.val) ≤ a (bookLabel s i) ∧
        a (bookLabel s i) ≤ localPhase e φ (7+(bookSlot s i).succ.val)
    rw [matching_slots C s SH i,phase_outer,phase_outer,W]
    exact C.bounds i
  have outer := realized_outer_chart (θ:=a) G.anchor (fun i=>(G.θRange i).1) IM OM HB
  have U : Projection (m ∘ rank s) (a ∘ rank s) :=
    project_middle G (scaled_upper U₁) (scaled_lower L₂) (scaled_upper U₅a) (scaled_upper R₆.2) s
  have FR := reflection_fix s
  have AX : (a ∘ rank s) 6 = 0 := by simpa only [Function.comp_apply,FR.2.2] using G.anchor
  have UT : (1000:ℝ) ≤ m 0 := by change (1000:ℝ) ≤ 1000*r 0;linarith only [P.unit 0]
  have UR : (1000:ℝ) ≤ (m ∘ rank s) 0 := by simpa only [Function.comp_apply,FR.1] using UT
  have ⟨lo,hi,seam⟩ := only_two_exact_seams U (inner_media_order IM) AX UR
  have LB : (1414:ℝ) ≤ m 1 := by simpa only [Function.comp_apply,FR.2.1] using larger_ge_1414 U
  have LA : m 0 ≤ 1420 := by simpa only [Function.comp_apply,FR.1] using lo.le
  have UB : m 1 ≤ 1850 := by simpa only [Function.comp_apply,FR.2.1] using hi.le
  have RAD : InBox broadMiddle (fun i=>m i.val) := by
    intro i
    fin_cases i
    · exact ⟨UT,LA⟩
    · exact ⟨LB,UB⟩
    · exact ⟨scaled_lower L₂,scaled_upper U₂⟩
    · exact ⟨scaled_lower L₃,scaled_upper U₃⟩
    · exact ⟨scaled_lower PFX.2.1,scaled_upper U₄⟩
    · exact ⟨scaled_lower PFX.2.2,scaled_upper U₅a⟩
    · exact ⟨scaled_lower R₆.1,scaled_upper R₆.2⟩
  rcases seam with early|late
  · exact ⟨phaseCase s false,m,a,RAD,G.equalOuter,G.positive,G.θRange,G.ordered,G.separated,
      early_phase_matches early,outer⟩
  · have o : (phaseAt (phaseCase s true)).outerOrder.Pairwise (fun i j=>a i ≤ a j) := by
      rwa [outer_layout_same s]
    exact ⟨phaseCase s true,m,a,RAD,G.equalOuter,G.positive,G.θRange,G.ordered,G.separated,
      late_phase_matches late,o⟩

end
end A023393MiddlePhysical
#print axioms A023393MiddlePhysical.project_middle
#print axioms A023393MiddlePhysical.middle_physics_yields_pose
