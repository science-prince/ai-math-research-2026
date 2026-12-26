import V814RelabelAndJoin

namespace A023393OuterChartRealization
open A023393FirstPhysicalJoin A023393CoarseInventory
noncomputable section

def outerBlock (lab : Fin 4→Nat) (g : Fin 4→Fin 6) (j : Fin 7) : List Nat :=
  (7+j.val)::(((List.finRange 4).filter fun i=>decide ((g i).val=j.val)).map lab)

def physicalOuterWord (lab : Fin 4→Nat) (g : Fin 4→Fin 6) : List Nat :=
  6::(List.finRange 7).flatMap (outerBlock lab g)

theorem ordered_outer_word {θ : Nat→ℝ} {lab : Fin 4→Nat} {g : Fin 4→Fin 6}
    (anchor : θ 6=0) (nonneg : ∀ i,0≤θ i)
    (C : Monotone (fun i : Fin 4=>θ (lab i)))
    (O : Monotone (fun i : Fin 7=>θ (7+i.val)))
    (slot : ∀ i, θ (7+(g i).castSucc.val)≤θ (lab i) ∧ θ (lab i)≤θ (7+(g i).succ.val)) :
    (physicalOuterWord lab g).Pairwise (fun i j=>θ i≤θ j) := by
  have atBase (i : Fin 7) (k : Nat) (H : k∈outerBlock lab g i) : θ (7+i.val)≤θ k := by
    rcases List.mem_cons.mp H with rfl | X
    · exact le_rfl
    · obtain ⟨u,U,rfl⟩ := List.mem_map.mp X
      have T : (g u).castSucc=i :=
        Fin.ext (of_decide_eq_true (List.mem_filter.mp U).2)
      simpa only [T] using (slot u).1
  have beforeBase (i j : Fin 7) (H : i < j) (x : Nat) (P : x∈outerBlock lab g i) :
      θ x≤θ (7+j.val) := by
    rcases List.mem_cons.mp P with rfl | T
    · exact O H.le
    · obtain ⟨u,U,rfl⟩ := List.mem_map.mp T
      have K : (g u).val=i.val := of_decide_eq_true (List.mem_filter.mp U).2
      have J : (g u).succ≤j := by
        change (g u).val+1≤j.val
        have h : i.val<j.val := H
        omega
      exact (slot u).2.trans (O J)
  have blocks (i : Fin 7) : (outerBlock lab g i).Pairwise (fun a b=>θ a≤θ b) := by
    apply List.pairwise_cons.mpr
    refine ⟨fun x hx=>atBase i x (List.mem_cons_of_mem _ hx),?_⟩
    apply List.pairwise_map.mpr
    have G : (List.finRange 4).Pairwise (fun a b=>θ (lab a)≤θ (lab b)) :=
      (List.pairwise_lt_finRange 4).imp (fun q=>C q.le)
    exact G.sublist List.filter_sublist
  unfold physicalOuterWord
  apply List.pairwise_cons.mpr
  constructor
  · intro i _
    simpa only [anchor] using nonneg i
  · apply List.pairwise_flatMap.mpr
    exact ⟨fun i _=>blocks i,
      (List.pairwise_lt_finRange 7).imp (fun G x X y Y=>(beforeBase _ _ G x X).trans (atBase _ y Y))⟩

def slotBook : Array (List Nat) := #[[0, 1, 3, 5], [0, 2, 3, 5], [0, 1, 3, 5], [0, 1, 3, 5], [0, 2, 3, 5], [0, 1, 3, 5], [0, 2, 4, 5], [0, 2, 4, 5], [0, 1, 3, 5], [0, 2, 3, 5], [0, 1, 3, 5], [0, 1, 3, 5], [0, 2, 3, 5], [0, 1, 3, 5], [0, 2, 3, 5], [0, 1, 3, 5], [0, 1, 3, 5], [0, 2, 3, 5]]

def bookLabel (s : Fin 18) (i : Fin 4) : Nat := rank s (i.val+2)
def slotNat (s : Fin 18) (i : Fin 4) : Nat :=
  ((slotBook[s.val]?).getD [])[i.val]?.getD 0

theorem slot_in_range : ∀ (s : Fin 18) (i : Fin 4),slotNat s i<6 := by decide +kernel
def bookSlot (s : Fin 18) (i : Fin 4) : Fin 6 := ⟨slotNat s i,slot_in_range s i⟩

theorem exact_outer_layout : ∀ s : Fin 18,
    physicalOuterWord (bookLabel s) (bookSlot s)=(phaseAt (phaseCase s false)).outerOrder :=
  by decide +kernel

theorem inner_media_order {θ : Nat→ℝ} {s : Fin 18}
    (C : Monotone (fun i : Fin 4 => θ (bookLabel s i))) :
    A023393LowProjection.media.Pairwise (fun i j=>θ (rank s i)≤θ (rank s j)) := by
  have E : A023393LowProjection.media=(List.finRange 4).map (fun i=>i.val+2) := by decide +kernel
  rw [E,List.pairwise_map]
  exact (List.pairwise_lt_finRange 4).imp (fun q=>C q.le)

theorem realized_outer_chart {θ : Nat→ℝ} {s : Fin 18}
    (anchor : θ 6=0) (nonneg : ∀ i,0≤θ i)
    (C : Monotone (fun i : Fin 4=>θ (bookLabel s i)))
    (O : Monotone (fun i : Fin 7=>θ (7+i.val)))
    (slot : ∀ i, θ (7+(bookSlot s i).castSucc.val)≤θ (bookLabel s i) ∧
      θ (bookLabel s i)≤θ (7+(bookSlot s i).succ.val)) :
    (phaseAt (phaseCase s false)).outerOrder.Pairwise (fun a b=>θ a≤θ b) := by
  rw [←exact_outer_layout s]
  exact ordered_outer_word anchor nonneg C O slot

end
end A023393OuterChartRealization
#print axioms A023393OuterChartRealization.ordered_outer_word
#print axioms A023393OuterChartRealization.exact_outer_layout
#print axioms A023393OuterChartRealization.realized_outer_chart
