import V789Cover
import V789Domain

namespace A023393UnifiedArcDispatch
open Set A023393FinalLiteralCertificates A023393RealCirculation

theorem known_leaf {n : Nat} (hn : n<55) : ∃ C, table[n]?=some C := by
  have H := exact_dispatch n hn
  cases h : table[n]? with
  | none => simp [dispatchOK,h] at H
  | some C => exact ⟨C,rfl⟩

theorem exact_occurrence_indices {n : Nat} (hn : n<55) {C : LiteralLeaf}
    (hC : table[n]?=some C) {w : LiteralWalk} (hw : w∈C.arcs)
    {e : LiteralStep} (he : e∈w.steps) : e.src<14 ∧ e.dst<14 ∧ e.src≠e.dst := by
  obtain ⟨r,d,_,dd⟩ := every_directed_arc hn hC hw he
  have G := descriptor_parts dd
  have J := G.1.1
  have K := G.1.2
  rcases G.2.2.1.1 with ⟨I,L⟩ | ⟨I,L⟩ <;> rw [I,L] <;> omega

theorem cell_infeasible {n : Nat} (hn : n<55) {m θ : Nat→ℝ}
    (M : InCell n m) (R : ∀ i,0<m i) (T : ∀ i,θ i∈Icc 0 Real.pi)
    (Order : Monotone (fun i : Fin 7=>m i.val)) (Cap : m 4+m 5≤6376)
    (Separation : ∀ i j, i<14→j<14→i≠j→sep (radius m i) (radius m j) (θ j-θ i))
    (I : (A023393LiteralChartOrders.chartAt n).innerOrder.Pairwise (fun i j=>θ i≤θ j))
    (O : (A023393LiteralChartOrders.chartAt n).outerOrder.Pairwise (fun i j=>θ i≤θ j)) : False := by
  obtain ⟨C,hC⟩ := known_leaf hn
  have M0 : C∈table := List.mem_of_getElem? hC
  have V := List.all_eq_true.mp all_checked C M0
  have acute_scale : 4≤(radius m 0)^2+(radius m 1)^2 := by
    obtain ⟨a,b⟩ := Separation 0 1 (by decide) (by decide) (by decide)
    unfold chord at a b
    linarith only [a,b]
  have acute_milli : 4000000≤(m 0)^2+(m 1)^2 := by
    have W : (radius m 0)^2+(radius m 1)^2=((m 0)^2+(m 1)^2)/1000000 := by
      unfold radius; ring
    rw [W] at acute_scale
    linarith only [acute_scale]
  have radpos (i : Nat) : 0<radius m i := div_pos (R i) (by norm_num)
  have L : A023393LiteralChartOrders.literalAt n=C := by
    simp only [A023393LiteralChartOrders.literalAt,hC,Option.getD_some]
  apply certificate_angular_infeasible V (fun i=>mixed m i.val) radpos T
    (every_domain_row hn hC M Order Cap acute_milli)
  intro w hw e he
  obtain ⟨A,B,N⟩ := exact_occurrence_indices hn hC hw he
  have order := A023393LiteralChartOrders.exact_chart_order hn
    (by simpa only [L] using hw) he I O
  exact ⟨order,Separation e.src e.dst A B N,all_literal_angles hn hC M R acute_scale hw he⟩

/-- These 14 exact normalized pieces cannot contain a configuration satisfying
the specified two chronological chart orders and signed geometric separation. -/
theorem fourteen_normalized_pieces_infeasible {e : A023393LiteralCover.Entry}
    (E : e∈A023393LiteralCover.entries) {m θ : Nat→ℝ}
    (B : A023393LiteralCover.InBox e.box (fun i=>m i.val))
    (Outer : ∀ i,7 ≤ i→m i=5013)
    (R : ∀ i,0<m i) (T : ∀ i,θ i∈Icc 0 Real.pi)
    (Order : Monotone (fun i : Fin 7=>m i.val)) (Cap : m 4+m 5≤6376)
    (Separation : ∀ i j, i<14→j<14→i≠j→sep (radius m i) (radius m j) (θ j-θ i))
    (InnerPhase : (A023393LiteralCover.rootChart e).innerOrder.Pairwise (fun i j=>θ i≤θ j))
    (OuterPhase : (A023393LiteralCover.rootChart e).outerOrder.Pairwise (fun i j=>θ i≤θ j)) : False := by
  have ac : 4≤(radius m 0)^2+(radius m 1)^2 := by
    obtain ⟨u,v⟩ := Separation 0 1 (by decide) (by decide) (by decide)
    unfold chord at u v
    linarith only [u,v]
  have am : 4000000≤(m 0)^2+(m 1)^2 := by
    have V : (radius m 0)^2+(radius m 1)^2=((m 0)^2+(m 1)^2)/1000000 := by
      unfold radius; ring
    rw [V] at ac
    linarith only [ac]
  obtain ⟨n,hn,hb,hh⟩ := A023393LiteralCover.exact_piece_with_chart E B Order Cap (R 0).le (R 1).le am
  exact cell_infeasible hn ⟨hb,Outer⟩ R T Order Cap Separation
    (by simpa only [hh] using InnerPhase) (by simpa only [hh] using OuterPhase)

end A023393UnifiedArcDispatch
#print axioms A023393UnifiedArcDispatch.exact_occurrence_indices
#print axioms A023393UnifiedArcDispatch.cell_infeasible
#print axioms A023393UnifiedArcDispatch.fourteen_normalized_pieces_infeasible
