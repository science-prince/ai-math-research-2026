import V788Real

namespace A023393UnifiedArcDispatch
open Set A023393FinalLiteralCertificates
open scoped BigOperators
noncomputable section

inductive RowTag where
  | upper (i : Fin 7)
  | lower (i : Fin 7)
  | acute
  | order2
  | order3
  | order4
  | cap

def rowTags : List RowTag := (List.finRange 7).map .upper ++ (List.finRange 7).map .lower ++
  [.acute,.order2,.order3,.order4,.cap]

structure DomainRow where
  i : Nat
  j : Nat
  u : Int
  v : Int
  bound : Int

def rowDesc (R : DomainRow) : Descriptor := ⟨0,R.i,R.j,0,0,0,0,R.u,R.v,0,1⟩

def rowOf (n : Nat) : RowTag→DomainRow
  | .upper i => ⟨i.val,0,1,0,powEndpoint (decide (i.val<2)) (radiiHi n i.val)⟩
  | .lower i => ⟨i.val,0,-1,0,-powEndpoint (decide (i.val<2)) (radiiLo n i.val)⟩
  | .acute => ⟨0,1,-1,-1,-4000000⟩
  | .order2 => ⟨2,3,1,-1,0⟩
  | .order3 => ⟨3,4,1,-1,0⟩
  | .order4 => ⟨4,5,1,-1,0⟩
  | .cap => ⟨4,5,1,1,6376⟩

def domainOK (n : Nat) (t : WeightedRow) (a : RowTag) : Bool :=
  let d := rowOf n a
  decide (d.bound=t.upper) &&
  (List.range 7).all (fun i => decide (entry t.coefficients i=coordCoeff (rowDesc d) i))

def domainData (n : Nat) : Bool :=
  match table[n]? with
  | none => false
  | some C => C.geometry.terms.all (fun t=>rowTags.any (domainOK n t))

theorem normalized_mixed_bounds {n : Nat} {m : Nat→ℝ} (M : InCell n m) (i : Nat) :
    (powEndpoint (decide (i<2)) (radiiLo n i):ℝ)≤mixed m i ∧
    mixed m i≤(powEndpoint (decide (i<2)) (radiiHi n i):ℝ) := by
  have B := cellBounds M i
  by_cases h : i<2
  · have nl : 0≤(radiiLo n i:ℝ) := Nat.cast_nonneg _
    have nm : 0≤m i := nl.trans B.1
    have nu : 0≤(radiiHi n i:ℝ) := Nat.cast_nonneg _
    simpa [mixed,powEndpoint,h] using
      And.intro ((sq_le_sq₀ nl nm).2 B.1) ((sq_le_sq₀ nm nu).2 B.2)
  · simpa [mixed,powEndpoint,h,Set.mem_Icc] using B

theorem rowOf_sound {n : Nat} {m : Nat→ℝ} (M : InCell n m)
    (O : Monotone (fun i : Fin 7=>m i.val)) (C : m 4+m 5≤6376)
    (A : 4000000≤(m 0)^2+(m 1)^2) (t : RowTag) :
    ((rowOf n t).u:ℝ)*mixed m (rowOf n t).i+
      ((rowOf n t).v:ℝ)*mixed m (rowOf n t).j≤((rowOf n t).bound:ℝ) := by
  cases t with
  | upper i => simpa [rowOf] using (normalized_mixed_bounds M i.val).2
  | lower i => simpa [rowOf] using (neg_le_neg (normalized_mixed_bounds M i.val).1)
  | acute =>
    have H : -((m 0)^2+(m 1)^2)≤(-4000000:ℝ) := neg_le_neg A
    norm_num [rowOf,mixed]
    linarith only [H]
  | order2 =>
    have H : m 2≤m 3 := O (show (2:Fin 7)≤3 by decide)
    norm_num [rowOf,mixed]
    linarith only [H]
  | order3 =>
    have H : m 3≤m 4 := O (show (3:Fin 7)≤4 by decide)
    norm_num [rowOf,mixed]
    linarith only [H]
  | order4 =>
    have H : m 4≤m 5 := O (show (4:Fin 7)≤5 by decide)
    norm_num [rowOf,mixed]
    linarith only [H]
  | cap => simpa [rowOf,mixed] using C

theorem match_row_sound {n : Nat} {m : Nat→ℝ} (M : InCell n m)
    (O : Monotone (fun i : Fin 7=>m i.val)) (C : m 4+m 5≤6376)
    (A : 4000000≤(m 0)^2+(m 1)^2) {t : WeightedRow} {a : RowTag}
    (h : domainOK n t a=true) :
    eval t.coefficients (fun i=>mixed m i.val)≤(t.upper:ℝ) := by
  let b := rowOf n a
  have H : (decide (b.bound=t.upper) &&
      (List.range 7).all (fun i => decide (entry t.coefficients i=coordCoeff (rowDesc b) i)))=true := h
  have B := Bool.and_eq_true_iff.mp H
  have E : b.bound=t.upper := of_decide_eq_true B.1
  let e : LiteralStep := ⟨0,0,false,t.coefficients,0⟩
  have f (i : Fin 7) : entry e.row i.val=coordCoeff (rowDesc b) i.val :=
    of_decide_eq_true (List.all_eq_true.mp B.2 i.val (List.mem_range.mpr i.isLt))
  have I (i : RowTag) : (rowOf n i).i<7 := by
    cases i <;> simp [rowOf]
  have J (i : RowTag) : (rowOf n i).j<7 := by cases i <;> simp [rowOf]
  have E₂ := eval_two m (rowDesc b) e f (fun h=>False.elim ((Nat.not_le_of_lt (I a)) h))
    (fun h=>False.elim ((Nat.not_le_of_lt (J a)) h))
  change eval t.coefficients (fun i=>mixed m i.val)=(b.u:ℝ)*mixed m b.i+(b.v:ℝ)*mixed m b.j at E₂
  rw [E₂,←E]
  exact rowOf_sound M O C A a

end
end A023393UnifiedArcDispatch

namespace A023393UnifiedArcDispatch
open A023393FinalLiteralCertificates
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock0 : (List.range' 0 5).all domainData=true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock1 : (List.range' 5 5).all domainData=true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock2 : (List.range' 10 5).all domainData=true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock3 : (List.range' 15 5).all domainData=true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock4 : (List.range' 20 5).all domainData=true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock5 : (List.range' 25 5).all domainData=true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock6 : (List.range' 30 5).all domainData=true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock7 : (List.range' 35 5).all domainData=true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock8 : (List.range' 40 5).all domainData=true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock9 : (List.range' 45 5).all domainData=true := by decide +kernel
set_option maxRecDepth 17000 in
set_option maxHeartbeats 1800000 in
private theorem domainBlock10 : (List.range' 50 5).all domainData=true := by decide +kernel
theorem exact_domain_data (n : Nat) (b : n<55) : domainData n=true := by
  by_cases h0 : n<5
  · exact List.all_eq_true.mp domainBlock0 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)
  by_cases h1 : n<10
  · exact List.all_eq_true.mp domainBlock1 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)
  by_cases h2 : n<15
  · exact List.all_eq_true.mp domainBlock2 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)
  by_cases h3 : n<20
  · exact List.all_eq_true.mp domainBlock3 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)
  by_cases h4 : n<25
  · exact List.all_eq_true.mp domainBlock4 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)
  by_cases h5 : n<30
  · exact List.all_eq_true.mp domainBlock5 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)
  by_cases h6 : n<35
  · exact List.all_eq_true.mp domainBlock6 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)
  by_cases h7 : n<40
  · exact List.all_eq_true.mp domainBlock7 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)
  by_cases h8 : n<45
  · exact List.all_eq_true.mp domainBlock8 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)
  by_cases h9 : n<50
  · exact List.all_eq_true.mp domainBlock9 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp domainBlock10 n (List.mem_range'_1.2 ⟨by omega,by omega⟩)

theorem every_domain_row {n : Nat} (hn : n<55) {G : LiteralLeaf} (hg : table[n]?=some G)
    {m : Nat→ℝ} (M : InCell n m) (O : Monotone (fun i : Fin 7=>m i.val))
    (C : m 4+m 5≤6376) (A : 4000000≤(m 0)^2+(m 1)^2)
    (t : WeightedRow) (ht : t∈G.geometry.terms) :
    eval t.coefficients (fun i=>mixed m i.val)≤(t.upper:ℝ) := by
  have h := exact_domain_data n hn
  unfold domainData at h
  rw [hg] at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp (List.all_eq_true.mp h t ht)
  exact match_row_sound M O C A ha

end A023393UnifiedArcDispatch
#print axioms A023393UnifiedArcDispatch.exact_domain_data
#print axioms A023393UnifiedArcDispatch.every_domain_row
