import V793EarlierReal

namespace A023393EarlierJoin
open Set A023393FinalLiteralCertificates A023393UnifiedArcDispatch A023393LiteralChartOrders A023393RealCirculation
open scoped BigOperators
noncomputable section

theorem earlier_mixed_bounds {n : Nat} {m : Nat→ℝ} (M : EarlyInBox n m) (i : Nat) :
    (powEndpoint (decide (i<2)) (earlyLo n i):ℝ)≤mixed m i ∧
    mixed m i≤(powEndpoint (decide (i<2)) (earlyHi n i):ℝ) := by
  have B := earlyBounds M i
  by_cases h : i<2
  · have nl : 0≤(earlyLo n i:ℝ) := Nat.cast_nonneg _
    have nm : 0≤m i := nl.trans B.1
    have nu : 0≤(earlyHi n i:ℝ) := Nat.cast_nonneg _
    simpa [mixed,powEndpoint,h] using
      And.intro ((sq_le_sq₀ nl nm).2 B.1) ((sq_le_sq₀ nm nu).2 B.2)
  · simpa [mixed,powEndpoint,h,Set.mem_Icc] using B

theorem earlier_rowOf_sound {n : Nat} {m : Nat→ℝ} (M : EarlyInBox n m)
    (O : Monotone (fun i : Fin 7=>m i.val)) (C : m 4+m 5≤6390)
    (A : 4000000≤(m 0)^2+(m 1)^2) (t : RowTag) :
    ((earlyRowOf n t).u:ℝ)*mixed m (earlyRowOf n t).i+
      ((earlyRowOf n t).v:ℝ)*mixed m (earlyRowOf n t).j≤((earlyRowOf n t).bound:ℝ) := by
  cases t with
  | upper i => simpa [earlyRowOf] using (earlier_mixed_bounds M i.val).2
  | lower i => simpa [earlyRowOf] using (neg_le_neg (earlier_mixed_bounds M i.val).1)
  | acute =>
    have H : -((m 0)^2+(m 1)^2)≤(-4000000:ℝ) := neg_le_neg A
    norm_num [earlyRowOf,rowOf,mixed]
    linarith only [H]
  | order2 =>
    have H : m 2≤m 3 := O (show (2:Fin 7)≤3 by decide)
    norm_num [earlyRowOf,rowOf,mixed]
    linarith only [H]
  | order3 =>
    have H : m 3≤m 4 := O (show (3:Fin 7)≤4 by decide)
    norm_num [earlyRowOf,rowOf,mixed]
    linarith only [H]
  | order4 =>
    have H : m 4≤m 5 := O (show (4:Fin 7)≤5 by decide)
    norm_num [earlyRowOf,rowOf,mixed]
    linarith only [H]
  | cap => simpa [earlyRowOf,rowOf,mixed] using C

theorem match_earlier_row_sound {n : Nat} {m : Nat→ℝ} (M : EarlyInBox n m)
    (O : Monotone (fun i : Fin 7=>m i.val)) (C : m 4+m 5≤6390)
    (A : 4000000≤(m 0)^2+(m 1)^2) {t : WeightedRow} {a : RowTag}
    (h : earlyDomainOK n t a=true) :
    eval t.coefficients (fun i=>mixed m i.val)≤(t.upper:ℝ) := by
  let b := earlyRowOf n a
  have H : (decide (b.bound=t.upper) &&
      (List.range 7).all (fun i => decide (entry t.coefficients i=coordCoeff (rowDesc b) i)))=true := h
  have B := Bool.and_eq_true_iff.mp H
  have E : b.bound=t.upper := of_decide_eq_true B.1
  let e : LiteralStep := ⟨0,0,false,t.coefficients,0⟩
  have f (i : Fin 7) : entry e.row i.val=coordCoeff (rowDesc b) i.val :=
    of_decide_eq_true (List.all_eq_true.mp B.2 i.val (List.mem_range.mpr i.isLt))
  have I (i : RowTag) : (earlyRowOf n i).i<7 := by
    cases i <;> simp [earlyRowOf,rowOf]
  have J (i : RowTag) : (earlyRowOf n i).j<7 := by cases i <;> simp [earlyRowOf,rowOf]
  have E₂ := eval_two m (rowDesc b) e f (fun h=>False.elim ((Nat.not_le_of_lt (I a)) h))
    (fun h=>False.elim ((Nat.not_le_of_lt (J a)) h))
  change eval t.coefficients (fun i=>mixed m i.val)=(b.u:ℝ)*mixed m b.i+(b.v:ℝ)*mixed m b.j at E₂
  rw [E₂,←E]
  exact earlier_rowOf_sound M O C A a

theorem exact_early_domain_rows {n : Nat} (h : n<62) {C : LiteralLeaf} (hC : earlyLeaf n=some C)
    {m : Nat→ℝ} (M : EarlyInBox n m) (O : Monotone (fun i:Fin 7=>m i.val))
    (A : 4000000≤(m 0)^2+(m 1)^2) (t : WeightedRow) (ht : t∈C.geometry.terms) :
    eval t.coefficients (fun i=>mixed m i.val)≤(t.upper:ℝ) := by
  have H := specific_data h hC
  have Y : (earlyHi n 4:ℝ)+(earlyHi n 5:ℝ)≤6390 := by exact_mod_cast H.2.2.2
  have Cap : m 4+m 5≤6390 := (add_le_add (earlyBounds M 4).2 (earlyBounds M 5).2).trans Y
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp (List.all_eq_true.mp H.2.2.1 t ht)
  exact match_earlier_row_sound M O Cap A ha

theorem known_early_leaf {n : Nat} (hn : n<62) : ∃ C, earlyLeaf n=some C := by
  have H := exact_all_data n hn
  cases h : earlyLeaf n with
  | none => simp [allData,h] at H
  | some C => exact ⟨C,rfl⟩

theorem early_indices {n : Nat} (hn : n<62) {C : LiteralLeaf}
    (hC : earlyLeaf n=some C) {w : LiteralWalk} (hw : w∈C.arcs)
    {e : LiteralStep} (he : e∈w.steps) : e.src<14 ∧ e.dst<14 ∧ e.src≠e.dst := by
  obtain ⟨r,d,_,dd⟩ := each_early_step hn hC hw he
  have G := early_parts dd
  have J := G.1.1
  have K := G.1.2
  rcases G.2.2.1.1 with ⟨I,L⟩ | ⟨I,L⟩ <;> rw [I,L] <;> omega

/-- All 62 original earlier boxes are excluded by genuine phase-order separation;
the 6.390 medium cap is derived from each original box. -/
theorem sixty_two_original_normalized_pieces_infeasible {n : Nat} (hn : n<62) {m θ : Nat→ℝ}
    (M : EarlyInBox n m) (R : ∀ i,0<m i) (T : ∀ i,θ i∈Icc 0 Real.pi)
    (Order : Monotone m)
    (Separation : ∀ i j, i<14→j<14→i≠j→sep (radius m i) (radius m j) (θ j-θ i))
    (I : (chartAtEarly n).innerOrder.Pairwise (fun i j=>θ i≤θ j))
    (O : (chartAtEarly n).outerOrder.Pairwise (fun i j=>θ i≤θ j)) : False := by
  obtain ⟨C,hC⟩ := known_early_leaf hn
  have Cmem : C∈A023393EarlierStructure.table := List.mem_of_getElem? hC
  have V := List.all_eq_true.mp A023393EarlierStructure.exact_earlier_certificates C Cmem
  have acute_scale : 4≤(radius m 0)^2+(radius m 1)^2 := by
    obtain ⟨a,b⟩ := Separation 0 1 (by decide) (by decide) (by decide)
    unfold chord at a b
    linarith only [a,b]
  have acute_milli : 4000000≤(m 0)^2+(m 1)^2 := by
    have W : (radius m 0)^2+(radius m 1)^2=((m 0)^2+(m 1)^2)/1000000 := by
      unfold radius; ring
    rw [W] at acute_scale
    linarith only [acute_scale]
  have rp (i : Nat) : 0<radius m i := div_pos (R i) (by norm_num)
  have F : Monotone (fun i :Fin 7=>m i.val) := fun _ _ h=>Order h
  apply certificate_angular_infeasible V (fun i=>mixed m i.val) rp T
    (exact_early_domain_rows hn hC M F acute_milli)
  intro w hw e he
  obtain ⟨A,B,N⟩ := early_indices hn hC hw he
  have m0 := (specific_data hn hC).2.1
  have k0 := List.all_eq_true.mp (List.all_eq_true.mp m0 w hw) e he
  exact ⟨order_ok_sound k0 I O, Separation e.src e.dst A B N,
    all_early_literal_angles hn hC M R acute_scale Order hw he⟩

end
end A023393EarlierJoin
#print axioms A023393EarlierJoin.exact_early_domain_rows
#print axioms A023393EarlierJoin.early_indices
#print axioms A023393EarlierJoin.sixty_two_original_normalized_pieces_infeasible
