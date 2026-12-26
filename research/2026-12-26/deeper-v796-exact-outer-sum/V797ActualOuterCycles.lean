import V796OuterFence
import V789Cover
import V788Real

namespace A023393OuterFence
open Set A023393RealCirculation A023393LiteralCover A023393LiteralChartOrders
open A023393UnifiedArcDispatch

noncomputable section

def ringA : List (Arc Nat) := [⟨6,7,false⟩,⟨7,8,false⟩,⟨8,9,false⟩,⟨9,4,false⟩,⟨4,10,false⟩,⟨10,11,false⟩,⟨11,12,false⟩,⟨12,5,false⟩,⟨5,13,false⟩,⟨13,6,true⟩]
def ringB : List (Arc Nat) := [⟨6,7,false⟩,⟨7,4,false⟩,⟨4,8,false⟩,⟨8,9,false⟩,⟨9,10,false⟩,⟨10,11,false⟩,⟨11,12,false⟩,⟨12,5,false⟩,⟨5,13,false⟩,⟨13,6,true⟩]

def atRing (E : Entry) : List (Arc Nat) := if E.mode=12 then ringA else ringB

def namedOrder (E : Entry) (a : Arc Nat) : Bool :=
  decide (a.src<14 ∧ a.dst<14 ∧ a.src≠a.dst) &&
  (if a.wrap then before a.dst a.src (rootChart E).outerOrder
   else before a.src a.dst (rootChart E).outerOrder)

theorem all_outer_ring_charts : entries.all (fun e=>(atRing e).all (namedOrder e))=true :=
  by decide +kernel

private theorem physical_ring_step {E : Entry} {r θ : Nat→ℝ}
    (he : E∈entries)
    (H : (rootChart E).outerOrder.Pairwise (fun i j=>θ i≤θ j))
    (N : ∀ i j, i<14 → j<14 → i≠j → sep (r i) (r j) (θ j-θ i))
    {a : Arc Nat} (ha : a∈atRing E) :
    (if a.wrap then θ a.dst≤θ a.src else θ a.src≤θ a.dst) ∧
    sep (r a.src) (r a.dst) (θ a.dst-θ a.src) ∧
    angle (r a.src) (r a.dst)≤angle (r a.src) (r a.dst) := by
  have B := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp all_outer_ring_charts E he) a ha)
  obtain ⟨I,J,U⟩ : a.src<14 ∧ a.dst<14 ∧ a.src≠a.dst := of_decide_eq_true B.1
  refine ⟨?_,N _ _ I J U,le_rfl⟩
  cases h : a.wrap
  · simp only [h,Bool.false_eq_true,if_false] at B ⊢
    exact before_sound B.2 H
  · simp only [h,if_true] at B ⊢
    exact before_sound B.2 H

private theorem actual_trace (E : Entry) : Trace (6:Nat) 6 (atRing E) := by
  have A : walkFrom (6:Nat) ringA=some 6 := by decide +kernel
  have B : walkFrom (6:Nat) ringB=some 6 := by decide +kernel
  by_cases h : E.mode=12
  · simpa only [atRing,if_pos h] using trace_of_walk A
  · simpa only [atRing,if_neg h] using trace_of_walk B

private theorem match_ring_sum (E : Entry) (r : Nat→ℝ)
    (F : ∀ i, 7 ≤ i → r i=outer) :
    traceCost (fun a=>angle (r a.src) (r a.dst)) (atRing E) =
      2*Γ (r 4)+2*Γ (r 5)+2*Γ (r 6)+4*δ-Real.pi := by
  have F7 := F 7 (by decide)
  have F8 := F 8 (by decide)
  have F9 := F 9 (by decide)
  have F10 := F 10 (by decide)
  have F11 := F 11 (by decide)
  have F12 := F 12 (by decide)
  have F13 := F 13 (by decide)
  have s (x : ℝ) : angle outer x=angle x outer :=
    A023393ClippedCorner.angular_symm outer x
  by_cases h : E.mode=12
  · simp [atRing,h,ringA,traceCost,gapCost,F7,F8,F9,F10,F11,F12,F13,s,Γ,δ]
    ring
  · simp [atRing,h,ringB,traceCost,gapCost,F7,F8,F9,F10,F11,F12,F13,s,Γ,δ]
    ring

theorem outer_budget_from_chronology {E : Entry} (he : E∈entries) {r θ : Nat→ℝ}
    (P : ∀ i,0<r i) (T : ∀ i,θ i∈Icc 0 Real.pi)
    (F : ∀ i, 7 ≤ i → r i=outer)
    (H : (rootChart E).outerOrder.Pairwise (fun i j=>θ i≤θ j))
    (N : ∀ i j, i<14 → j<14 → i≠j → sep (r i) (r j) (θ j-θ i)) :
    2*Γ (r 4)+2*Γ (r 5)+2*Γ (r 6)+4*δ≤Real.pi := by
  have J := trace_le (bound:=fun a=>angle (r a.src) (r a.dst)) (actual_trace E) P T
    (fun a ha=>physical_ring_step he H N ha)
  rw [match_ring_sum E r F,sub_self] at J
  linarith only [J]

theorem exact_ordinary_outer_fences {E : Entry} (he : E∈entries) {m θ : Nat→ℝ}
    (P : ∀ i,0<m i) (T : ∀ i,θ i∈Icc 0 Real.pi)
    (F : ∀ i, 7 ≤ i → m i=5013)
    (H : (rootChart E).outerOrder.Pairwise (fun i j=>θ i≤θ j))
    (N : ∀ i j, i<14 → j<14 → i≠j → sep (radius m i) (radius m j) (θ j-θ i))
    (O : m 4≤m 5) (U : m 5≤3195)
    (H6 : m 6∈Icc 3740 3785) :
    m 4+m 5<6375 ∧ m 4<3188 := by
  have p (i : Nat) : 0<radius m i := div_pos (P i) (by norm_num)
  have f (i : Nat) (hi : 7 ≤ i) : radius m i=outer := by unfold radius outer; rw [F i hi]
  have A : radius m 4≤radius m 5 :=
    div_le_div_of_nonneg_right O (by norm_num)
  have B : radius m 5≤3195/1000 := div_le_div_of_nonneg_right U (by norm_num)
  have C : radius m 6∈Icc (3740/1000:ℝ) (3785/1000) :=
    ⟨div_le_div_of_nonneg_right H6.1 (by norm_num),div_le_div_of_nonneg_right H6.2 (by norm_num)⟩
  have K := coupled_sum_fence A B C (outer_budget_from_chronology he p T f H N)
  unfold radius at K
  constructor <;> linarith only [K,O]

end
end A023393OuterFence
#print axioms A023393OuterFence.all_outer_ring_charts
#print axioms A023393OuterFence.outer_budget_from_chronology
#print axioms A023393OuterFence.exact_ordinary_outer_fences
