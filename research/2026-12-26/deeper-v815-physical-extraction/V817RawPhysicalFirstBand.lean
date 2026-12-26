import V815PhysicalRailLibrary
import V816OuterWord

namespace A023393OriginalFirstBand
open Set
open V815A023393PriorProjectionSmall V815A023393M5 V815A023393CertifiedHighAngles
open V815A023393ActualOuterChain V815A023393HighestPrefixRails V815A023393R2PhysicalChart
open V815A023393OrdinaryHighActualArcs V815A023393OrdinaryShapeExtraction V815A023393PhysicalOrdinaryFrame
open V815A023393ActualShapeAddress V815A023393SortedAtlas
open A023393FirstPhysicalJoin A023393OuterChartRealization
noncomputable section

def actualIndex (e : Fin 7 ≃ Fin 7) (i : Nat) : Fin 14 :=
  if h : i  < 7 then ⟨i, by omega⟩ else outIndex e (i-7)

theorem index_zero_to_six (e : Fin 7 ≃ Fin 7) (i : Fin 14) (H : i.val  < 7) :
    actualIndex e i.val=i := by simp [actualIndex,H]

theorem index_after_six (e : Fin 7 ≃ Fin 7) (i : Nat) (H : 7 ≤ i) :
    (7:Fin 14) ≤ actualIndex e i := by
  rw [actualIndex,dif_neg (by omega : ¬ i<7)]
  exact out_saturated e _

theorem injective_on_first_fourteen (e : Fin 7 ≃ Fin 7) {i j : Nat}
    (I : i  < 14) (J : j  < 14) (E : actualIndex e i=actualIndex e j) : i=j := by
  by_cases a : i<7 <;> by_cases b : j<7
  · simpa only [actualIndex,dif_pos a,dif_pos b] using congrArg Fin.val E
  · have U := index_after_six e j (by omega)
    rw [←E,actualIndex,dif_pos a] at U
    change 7 ≤ i at U
    omega
  · have U := index_after_six e i (by omega)
    rw [E,actualIndex,dif_pos b] at U
    change 7 ≤ j at U
    omega
  · simp only [actualIndex,dif_neg a,dif_neg b] at E
    have T := e.injective (outer_index_inj E)
    have V := congrArg Fin.val T
    change (i-7)%7=(j-7)%7 at V
    rw [Nat.mod_eq_of_lt (by omega : i-7 < 7),Nat.mod_eq_of_lt (by omega : j-7 < 7)] at V
    omega

def milli (e : Fin 7 ≃ Fin 7) (r : Fin 14 → ℝ) (i : Nat) : ℝ := 1000*r (actualIndex e i)
def localPhase (e : Fin 7 ≃ Fin 7) (θ : Fin 14 → ℝ) (i : Nat) : ℝ := θ (actualIndex e i)

theorem milli_outer {r : Fin 14 → ℝ} (e : Fin 7 ≃ Fin 7)
    (OR : ∀ i : Fin 14,7 ≤ i → r i=rad 5013) {i : Nat} (H : 7 ≤ i) :
    milli e r i=5013 := by
  unfold milli
  rw [OR _ (index_after_six e i H)]
  norm_num [rad]

theorem milli_order {r θ : Fin 14 → ℝ} (P : Rays r θ) (e : Fin 7 ≃ Fin 7)
    (OR : ∀ i : Fin 14,7 ≤ i → r i=rad 5013) : Monotone (milli e r) := by
  intro i j H
  by_cases B : j<7
  · have A : i<7 := lt_of_le_of_lt H B
    unfold milli
    rw [actualIndex,dif_pos A,actualIndex,dif_pos B]
    exact mul_le_mul_of_nonneg_left (P.ru (show (⟨i,by omega⟩:Fin 14) ≤ ⟨j,by omega⟩ from H)) (by norm_num)
  · by_cases A : i<7
    · have J := index_after_six e j (by omega)
      have K : actualIndex e i ≤ actualIndex e j := by
        rw [actualIndex,dif_pos A]
        exact (show (⟨i,by omega⟩:Fin 14) ≤ 7 from by change i ≤ 7;omega).trans J
      exact mul_le_mul_of_nonneg_left (P.ru K) (by norm_num)
    · rw [milli_outer e OR (by omega : 7 ≤ i),milli_outer e OR (by omega : 7 ≤ j)]

theorem scaled_radius (e : Fin 7 ≃ Fin 7) (r : Fin 14 → ℝ) (i : Nat) :
    A023393CoarseCycles.radius (milli e r) i=r (actualIndex e i) := by
  unfold A023393CoarseCycles.radius milli
  ring

theorem normalized_physical {r θ : Fin 14 → ℝ} (P : Rays r θ) (e : Fin 7 ≃ Fin 7)
    (OR : ∀ i : Fin 14,7 ≤ i → r i=rad 5013) (Z : θ 6=0) :
    Physical (milli e r) (localPhase e θ) := by
  refine ⟨fun i=>mul_pos (by norm_num) ((by norm_num : (0:ℝ) < 1).trans_le (P.unit _)),
    fun i=>P.angle _,milli_order P e OR,fun i I=>milli_outer e OR I,?_,Z⟩
  intro i j I J N
  rw [scaled_radius,scaled_radius]
  exact P.pair _ _ (fun H=>N (injective_on_first_fourteen e I J H))

theorem exact_atlas_view : ∀ s : Fin 18,shapeAtlas[s.val]?.getD ([],[]) =
    (6::(medialBook[s.val]?).getD [],0::(slotBook[s.val]?).getD []) := by decide +kernel

theorem matching_labels {a : Fin 7 → ℝ} {t : Fin 4 → ℝ} (C : FourSlots a t)
    (s : Fin 18) (H : shapeAtlas[s.val]?.getD ([],[])=(6::labelList C.order,0::slotList C.slots))
    (i : Fin 4) : bookLabel s i=(ordinaryIndex (C.order i)).val := by
  have E := (exact_atlas_view s).symm.trans H
  have L := (List.cons.inj (congrArg Prod.fst E)).2
  have I := i.isLt
  unfold bookLabel rank
  rw [if_pos (show 2 ≤ i.val+2 ∧ i.val+2 < 6 by omega),show i.val+2-2=i.val by omega,L]
  simp only [labelList,List.getElem?_ofFn,dif_pos I,Option.getD_some]
  change (C.order i).val+2=2+(C.order i).val
  exact Nat.add_comm _ _

theorem matching_slots {a : Fin 7 → ℝ} {t : Fin 4 → ℝ} (C : FourSlots a t)
    (s : Fin 18) (H : shapeAtlas[s.val]?.getD ([],[])=(6::labelList C.order,0::slotList C.slots))
    (i : Fin 4) : bookSlot s i=C.slots i := by
  have E := (exact_atlas_view s).symm.trans H
  have L := (List.cons.inj (congrArg Prod.snd E)).2
  apply Fin.ext
  change ((slotBook[s.val]?).getD [])[i.val]?.getD 0=(C.slots i).val
  rw [L]
  exact slot_get C.slots i

theorem phase_outer (e : Fin 7 ≃ Fin 7) (θ : Fin 14 → ℝ) (i : Fin 7) :
    localPhase e θ (7+i.val)=sortedOuter θ e i := by
  unfold localPhase sortedOuter
  rw [actualIndex,dif_neg (by omega : ¬ 7+i.val<7)]
  unfold outIndex
  rw [show 7+i.val-7=i.val by omega]
  have V : (⟨i.val%7,Nat.mod_lt _ (by decide)⟩:Fin 7)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [V]

private theorem scale_from_lower {x : ℝ} {n : Nat} (H : rad n ≤ x) : (n:ℝ) ≤ 1000*x := by
  unfold rad at H
  linarith

private theorem scale_from_upper {x : ℝ} {n : Nat} (H : x ≤ rad n) : 1000*x ≤ (n:ℝ) := by
  unfold rad at H
  linarith

/-- The closed first radial band, for arbitrary physical antipodal rays.
The chart, cuts, every coordinate rail, and both possible placements of the
two low radii are derived from the original hypotheses. -/
theorem physical_first_radial_band {r θ : Fin 14 → ℝ} (P : Rays r θ)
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
  exact first_band_from_high_frame G R s (inner_media_order IM)
    (realized_outer_chart G.anchor (fun i=>(G.θRange i).1) IM OM HB)

end
end A023393OriginalFirstBand
#print axioms A023393OriginalFirstBand.injective_on_first_fourteen
#print axioms A023393OriginalFirstBand.normalized_physical
#print axioms A023393OriginalFirstBand.exact_atlas_view
#print axioms A023393OriginalFirstBand.physical_first_radial_band
