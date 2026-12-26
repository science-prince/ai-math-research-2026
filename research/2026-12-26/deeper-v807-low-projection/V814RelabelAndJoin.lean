import V813ExactLowProjection
import V806CompleteNormalizedBand

namespace A023393FirstPhysicalJoin
open Set A023393LiteralCover A023393CoarseCycles
open A023393CoarseInventory A023393CoarseComplete A023393LowProjection
noncomputable section

def medialBook : Array (List Nat) := #[[2, 3, 4, 5], [2, 3, 4, 5], [2, 3, 5, 4], [2, 4, 3, 5], [2, 4, 3, 5], [2, 4, 5, 3], [2, 5, 3, 4], [2, 5, 4, 3], [3, 2, 4, 5], [3, 2, 4, 5], [3, 2, 5, 4], [3, 4, 2, 5], [3, 4, 2, 5], [4, 2, 3, 5], [4, 2, 3, 5], [4, 2, 5, 3], [4, 3, 2, 5], [4, 3, 2, 5]]

def rank (s : Fin 18) (i : Nat) : Nat :=
  if 2 ≤ i ∧ i < 6 then ((medialBook[s.val]?).getD [])[i-2]?.getD 0 else i

def phaseCase (s : Fin 18) (late : Bool) : Fin 36 :=
  ⟨2*s.val + (if late then 1 else 0),by
    have J := s.isLt
    cases late <;> simp <;> omega⟩

private theorem rank_id_table : ∀ s : Fin 18,
    rank s 0 = 0 ∧ rank s 1 = 1 ∧ rank s 6=6 := by decide +kernel

private theorem rank_small_medial : ∀ (s : Fin 18) (i : Fin 7), 2 ≤ i.val → i.val < 6 →
    2 ≤ rank s i.val ∧ rank s i.val < 6 := by decide +kernel

private theorem rank_domain : ∀ (s : Fin 18) (i : Fin 7),rank s i.val < 7 := by decide +kernel

private theorem rank_injective : ∀ (s : Fin 18) (i j : Fin 7),i≠j → rank s i.val≠rank s j.val :=
  by decide +kernel

theorem early_layout_exact : ∀ s : Fin 18,
    seamEarly.map (rank s)=(phaseAt (phaseCase s false)).innerOrder := by decide +kernel

theorem late_layout_exact : ∀ s : Fin 18,
    seamLate.map (rank s)=(phaseAt (phaseCase s true)).innerOrder := by decide +kernel

theorem outer_layout_same : ∀ s : Fin 18,
    (phaseAt (phaseCase s true)).outerOrder=(phaseAt (phaseCase s false)).outerOrder := by decide +kernel

theorem early_phase_matches {s : Fin 18} {θ : Nat→ℝ}
    (W : seamEarly.Pairwise (fun i j=>θ (rank s i)≤θ (rank s j))) :
    (phaseAt (phaseCase s false)).innerOrder.Pairwise (fun i j=>θ i≤θ j) := by
  rw [←early_layout_exact s,List.pairwise_map]
  exact W

theorem late_phase_matches {s : Fin 18} {θ : Nat→ℝ}
    (W : seamLate.Pairwise (fun i j=>θ (rank s i)≤θ (rank s j))) :
    (phaseAt (phaseCase s true)).innerOrder.Pairwise (fun i j=>θ i≤θ j) := by
  rw [←late_layout_exact s,List.pairwise_map]
  exact W

structure RadialPremises (m : Nat→ℝ) : Prop where
  unit : 1000≤m 0
  bCap : m 1≤1960
  mid2 : m 2∈Icc 2193 3034
  mid3 : m 3∈Icc 2635 3107
  mid4 : m 4∈Icc 2828 3195
  mid5 : m 5∈Icc 3113 3195
  high : m 6∈Icc 3740 3785

structure Physical (m θ : Nat→ℝ) : Prop where
  positive : ∀ i,0<m i
  θRange : ∀ i,θ i∈Icc 0 Real.pi
  ordered : Monotone m
  equalOuter : ∀ (i : Nat), 7 ≤ i → m i=5013
  separated : ∀ i j,i<14 → j<14 → i≠j →
    A023393RealCirculation.sep (radius m i) (radius m j) (θ j-θ i)
  anchor : θ 6=0

theorem relabeled_projection {m θ : Nat→ℝ} (G : Physical m θ) (R : RadialPremises m)
    (s : Fin 18) : Projection (m ∘ rank s) (θ ∘ rank s) := by
  have F := rank_id_table s
  refine ⟨fun i=>G.positive _,fun i=>G.θRange _,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Function.comp_apply,F.1,F.2.1] using G.ordered (show (0:Nat)≤1 by decide)
  · simpa only [Function.comp_apply,F.2.1] using R.bCap
  · intro i L U
    have j : 2 ≤ rank s i ∧ rank s i < 6 := rank_small_medial s ⟨i,by omega⟩ L U
    exact ⟨(by norm_num : (2000:ℝ)≤2193).trans (R.mid2.1.trans (G.ordered j.1)),
      (G.ordered (Nat.le_of_lt_succ j.2)).trans R.mid5.2⟩
  · intro i L U
    have j : 2 ≤ rank s i ∧ rank s i < 6 := rank_small_medial s ⟨i,by omega⟩ L U
    simpa only [Function.comp_apply,F.2.2] using G.ordered (Nat.le_of_lt j.2)
  · simpa only [Function.comp_apply,F.2.2] using R.high.2.trans (by norm_num : (3785:ℝ)≤3796)
  · intro i j I J N
    exact G.separated _ _ ((rank_domain s ⟨i,I⟩).trans (by decide))
      ((rank_domain s ⟨j,J⟩).trans (by decide))
      (rank_injective s ⟨i,I⟩ ⟨j,J⟩ (fun E=>N (congrArg Fin.val E)))

private theorem normalized_rails {m : Nat→ℝ} (R : RadialPremises m) (B : (1414:ℝ)≤m 1)
    (L : m 0≤1420) (U : m 1≤1850) : InBox broadFirst (fun i=>m i.val) := by
  intro i
  fin_cases i
  · exact ⟨R.unit,L⟩
  · exact ⟨B,U⟩
  · exact R.mid2
  · exact R.mid3
  · exact R.mid4
  · exact R.mid5
  · exact R.high

/-- First-band contradiction given the actual four-medium/outer chronological
address, before assuming either low placement or refined low radial cap. -/
theorem first_band_from_high_frame {m θ : Nat→ℝ} (G : Physical m θ) (R : RadialPremises m) (s : Fin 18)
    (C : media.Pairwise (fun a b=>θ (rank s a)≤θ (rank s b)))
    (O : (phaseAt (phaseCase s false)).outerOrder.Pairwise (fun a b=>θ a≤θ b)) : False := by
  have U := relabeled_projection G R s
  have F := rank_id_table s
  have A : (θ ∘ rank s) 6=0 := by simpa only [Function.comp_apply,F.2.2] using G.anchor
  have X : 1000≤(m ∘ rank s) 0 := by simpa only [Function.comp_apply,F.1] using R.unit
  have ⟨lo,hi,hor⟩ := only_two_exact_seams U C A X
  have Y : (1414:ℝ)≤m 1 := by simpa only [Function.comp_apply,F.2.1] using larger_ge_1414 U
  have E : m 0≤1420 := by simpa only [Function.comp_apply,F.1] using lo.le
  have J : m 1≤1850 := by simpa only [Function.comp_apply,F.2.1] using hi.le
  have D := normalized_rails R Y E J
  rcases hor with l | u
  · exact broad_first_cover (phaseCase s false) ⟨D,G.equalOuter,G.positive,G.θRange,G.ordered,G.separated,early_phase_matches l,O⟩
  · have O' : (phaseAt (phaseCase s true)).outerOrder.Pairwise (fun a b=>θ a≤θ b) := by
      rwa [outer_layout_same s]
    exact broad_first_cover (phaseCase s true) ⟨D,G.equalOuter,G.positive,G.θRange,G.ordered,G.separated,late_phase_matches u,O'⟩

end
end A023393FirstPhysicalJoin
#print axioms A023393FirstPhysicalJoin.early_layout_exact
#print axioms A023393FirstPhysicalJoin.outer_layout_same
#print axioms A023393FirstPhysicalJoin.first_band_from_high_frame
