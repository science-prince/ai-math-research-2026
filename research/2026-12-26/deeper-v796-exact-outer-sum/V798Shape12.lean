import V797ActualOuterCycles

namespace A023393OuterFence
open Set A023393RealCirculation A023393LiteralCover A023393LiteralChartOrders
open A023393UnifiedArcDispatch A023393LiteralRealGateBridge A023393SignedClosureFixture
open A023393RawArcInstantiation A023393FourRaySexticFixture
noncomputable section

theorem gamma_concave_full : ConcaveOn ℝ (Icc (3013/1000:ℝ) (3195/1000)) Γ := by
  have y2 : 2≤outer := by norm_num [outer]
  have y0 : 0<outer := by norm_num [outer]
  have Q (x : ℝ) (hx:x∈Icc (3013/1000:ℝ) (3195/1000)) :
      0<x ∧ 4≤x^2+outer^2 ∧ |x-outer|≤2 := by
    refine ⟨by linarith only [hx.1],?_,?_⟩
    · have h : 4≤outer^2 := by norm_num [outer]
      linarith only [sq_nonneg x,h]
    · have q := hx.1
      have t := hx.2
      unfold outer
      exact abs_le.mpr ⟨by linarith only [q],by linarith only [t]⟩
  have C := A023393AffineEnvelope.raw_stable_angle_concave A023393ClippedCorner.concave_arccos01
    (fun _ _ _ _ h=>Real.arccos_le_arccos h) y2 (convex_Icc _ _) Q
  refine C.congr ?_
  intro x hx
  have H := Q x hx
  have T := A023393AffineEnvelope.raw_cap_in_unit H.1 y0 H.2.1 H.2.2
  unfold Γ A023393RealCirculation.angle
  change Real.arccos (A023393AffineEnvelope.cap x outer)=
    Real.arccos (max 0 (A023393AffineEnvelope.cap x outer))
  rw [max_eq_right T.1]


theorem eta_concave_left {y : ℝ} (hy : y∈Icc (3013/1000:ℝ) (3195/1000)) :
    ConcaveOn ℝ (Icc (3013/1000:ℝ) (3195/1000)) (fun x=>angle x y) := by
  have y2 : 2≤y := by linarith only [hy.1]
  have y0 : 0<y := zero_lt_two.trans_le y2
  have yy : (2:ℝ)^2≤y^2 := (sq_le_sq₀ (by norm_num) y0.le).2 y2
  have Q (x : ℝ) (hx:x∈Icc (3013/1000:ℝ) (3195/1000)) :
      0<x ∧ 4≤x^2+y^2 ∧ |x-y|≤2 :=
    ⟨by linarith only [hx.1],by linarith only [yy,sq_nonneg x],
      abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩⟩
  have C := A023393AffineEnvelope.raw_stable_angle_concave A023393ClippedCorner.concave_arccos01
    (fun _ _ _ _ h=>Real.arccos_le_arccos h) y2 (convex_Icc _ _) Q
  refine C.congr ?_
  intro x hx
  have H := Q x hx
  have T := A023393AffineEnvelope.raw_cap_in_unit H.1 y0 H.2.1 H.2.2
  change Real.arccos (A023393AffineEnvelope.cap x y)=
    Real.arccos (max 0 (A023393AffineEnvelope.cap x y))
  rw [max_eq_right T.1]

def combinedAngle (a b : ℝ) : ℝ := Γ a+Γ b+angle a b

theorem combined_concave_left {y : ℝ} (hy : y∈Icc (3013/1000:ℝ) (3195/1000)) :
    ConcaveOn ℝ (Icc (3108/1000:ℝ) (3195/1000)) (fun x=>combinedAngle x y) := by
  have G := (gamma_concave_full.add (concaveOn_const (Γ y) (convex_Icc _ _))).add (eta_concave_left hy)
  apply G.subset _ (convex_Icc _ _)
  intro z hz
  exact ⟨by linarith only [hz.1],hz.2⟩

theorem combined_concave_right {x : ℝ} (hx : x∈Icc (3108/1000:ℝ) (3195/1000)) :
    ConcaveOn ℝ (Icc (3013/1000:ℝ) (3195/1000)) (combinedAngle x) := by
  have X : x∈Icc (3013/1000:ℝ) (3195/1000) := ⟨by linarith only [hx.1],hx.2⟩
  have G := ((concaveOn_const (Γ x) (convex_Icc _ _)).add gamma_concave_full).add (eta_concave_left X)
  refine G.congr ?_
  intro z _
  unfold combinedAngle
  change Γ x+Γ z+angle z x=Γ x+Γ z+angle x z
  rw [show angle z x=angle x z from A023393ClippedCorner.angular_symm z x]

private theorem gate_for_shape12 {p q k : Nat} (P : 0<p) (Q : 0<q)
    (H : goodGate (rawQNum p q) (rawQDen p q) k=true) :
    (k:ℝ)*oneTick≤A023393RealCirculation.angle (μ p) (μ q) := by
  have F := gate_scaled_cosine H
  rw [←cap_at_milli P Q] at F
  have T := gate_reflects_exact _ _ _ H
  have W : 0≤(rawQNum p q:ℝ) := by exact_mod_cast T.1
  have U : 0≤(rawQNum p q:ℝ)/(rawQDen p q:ℝ) :=
    div_nonneg W (Int.cast_pos.mpr T.2.1).le
  rw [←cap_at_milli P Q] at U
  have r := tick_range T.2.2.1
  have J := Real.arccos_le_arccos F
  rw [Real.arccos_cos r.1 r.2] at J
  have E : ((Int.ofNat k:Int):ℝ)=(k:ℝ) := Int.cast_natCast _
  unfold A023393RealCirculation.angle
  change _≤Real.arccos (max 0 (A023393AffineEnvelope.cap (μ p) (μ q)))
  rw [max_eq_right U]
  simpa only [scale,E] using J


private theorem point_bound_0 : 49166*oneTick≤angle (3108/1000) (5013/1000) :=
  gate_for_shape12 (p:=3108) (q:=5013) (k:=49166) (by decide) (by decide) (by decide +kernel)
private theorem point_bound_1 : 66421*oneTick≤angle (3195/1000) (5013/1000) :=
  gate_for_shape12 (p:=3195) (q:=5013) (k:=66421) (by decide) (by decide) (by decide +kernel)
private theorem point_bound_2 : 211680*oneTick≤angle (3108/1000) (3013/1000) :=
  gate_for_shape12 (p:=3108) (q:=3013) (k:=211680) (by decide) (by decide) (by decide +kernel)
private theorem point_bound_3 : 208014*oneTick≤angle (3195/1000) (3013/1000) :=
  gate_for_shape12 (p:=3195) (q:=3013) (k:=208014) (by decide) (by decide) (by decide +kernel)
private theorem point_bound_4 : 205376*oneTick≤angle (3108/1000) (3195/1000) :=
  gate_for_shape12 (p:=3108) (q:=3195) (k:=205376) (by decide) (by decide) (by decide +kernel)
private theorem point_bound_5 : 202660*oneTick≤angle (3195/1000) (3195/1000) :=
  gate_for_shape12 (p:=3195) (q:=3195) (k:=202660) (by decide) (by decide) (by decide +kernel)
private theorem point_bound_6 : 114006*oneTick≤angle (3740/1000) (5013/1000) :=
  gate_for_shape12 (p:=3740) (q:=5013) (k:=114006) (by decide) (by decide) (by decide +kernel)
private theorem point_bound_7 : 127851*oneTick≤angle (5013/1000) (5013/1000) :=
  gate_for_shape12 (p:=5013) (q:=5013) (k:=127851) (by decide) (by decide) (by decide +kernel)

theorem exact_combined_rectangle {x y : ℝ}
    (X : x∈Icc (3108/1000:ℝ) (3195/1000))
    (Y : y∈Icc (3013/1000:ℝ) (3195/1000)) :
    260846*oneTick≤combinedAngle x y := by
  have a : 49166*oneTick≤Γ (3108/1000) := point_bound_0
  have b : 66421*oneTick≤Γ (3195/1000) := point_bound_1
  have z : 0≤Γ (3013/1000) := Real.arccos_nonneg _
  have h00 : 260846*oneTick≤combinedAngle (3108/1000) (3013/1000) := by
    unfold combinedAngle
    linarith only [a,z,point_bound_2]
  have h10 : 260846*oneTick≤combinedAngle (3195/1000) (3013/1000) := by
    unfold combinedAngle
    linarith only [b,z,point_bound_3,oneTick_pos]
  have h01 : 260846*oneTick≤combinedAngle (3108/1000) (3195/1000) := by
    unfold combinedAngle
    linarith only [a,b,point_bound_4,oneTick_pos]
  have h11 : 260846*oneTick≤combinedAngle (3195/1000) (3195/1000) := by
    unfold combinedAngle
    linarith only [b,point_bound_5,oneTick_pos]
  have H := A023393AffineEnvelope.rectangle_endpoint_affine
    (f:=combinedAngle) (A:=0) (B:=0) (C:=260846*oneTick)
    (fun _ h=>combined_concave_left h) (fun _ h=>combined_concave_right h) X Y
    (by simpa only [zero_mul,zero_add] using h00) (by simpa only [zero_mul,zero_add] using h10)
    (by simpa only [zero_mul,zero_add] using h01) (by simpa only [zero_mul,zero_add] using h11)
  simpa only [zero_mul,zero_add] using H

theorem special_shape12_narrowing {x y h : ℝ} (X : x≤3195/1000)
    (Y : y∈Icc (3013/1000:ℝ) (3195/1000))
    (H : h∈Icc (3740/1000:ℝ) (3785/1000))
    (C : combinedAngle x y+2*Γ h+4*δ≤Real.pi) :
    x<3108/1000 := by
  by_contra notLt
  have A := exact_combined_rectangle ⟨le_of_not_gt notLt,X⟩ Y
  have h0 : (3740/1000:ℝ)∈Icc (3013/1000:ℝ) (3785/1000) := by norm_num
  have hH : h∈Icc (3013/1000:ℝ) (3785/1000) := ⟨by linarith only [H.1],H.2⟩
  have B := gamma_monotone h0 hH H.1
  have m : 114006*oneTick≤Γ (3740/1000) := point_bound_6
  have d : 127851*oneTick≤δ := point_bound_7
  unfold oneTick at A m d
  linarith only [A,m,d,B,C,Real.pi_pos]

def diagonalShape12 : List (Arc Nat) := [⟨6,7,false⟩,⟨7,8,false⟩,⟨8,9,false⟩,⟨9,4,false⟩,⟨4,2,false⟩,⟨2,11,false⟩,⟨11,12,false⟩,⟨12,13,false⟩,⟨13,6,true⟩]

theorem shape12_actual_chart :
    entries.all (fun e=>if e.mode=12 then diagonalShape12.all (namedOrder e) else true)=true :=
  by decide +kernel

private theorem diag_shape12_physical {E : Entry} {r θ : Nat→ℝ}
    (he : E∈entries) (m12 : E.mode=12)
    (H : (rootChart E).outerOrder.Pairwise (fun i j=>θ i≤θ j))
    (N : ∀ i j, i<14 → j<14 → i≠j → sep (r i) (r j) (θ j-θ i))
    {a : Arc Nat} (ha : a∈diagonalShape12) :
    (if a.wrap then θ a.dst≤θ a.src else θ a.src≤θ a.dst) ∧
    sep (r a.src) (r a.dst) (θ a.dst-θ a.src) ∧
    angle (r a.src) (r a.dst)≤angle (r a.src) (r a.dst) := by
  have Ch := List.all_eq_true.mp shape12_actual_chart E he
  rw [if_pos m12] at Ch
  have B := Bool.and_eq_true_iff.mp (List.all_eq_true.mp Ch a ha)
  obtain ⟨I,J,U⟩ : a.src<14 ∧ a.dst<14 ∧ a.src≠a.dst := of_decide_eq_true B.1
  refine ⟨?_,N _ _ I J U,le_rfl⟩
  cases h : a.wrap
  · simp only [h,Bool.false_eq_true,if_false] at B ⊢
    exact before_sound B.2 H
  · simp only [h,if_true] at B ⊢
    exact before_sound B.2 H

theorem actual_shape12_budget {E : Entry} (he : E∈entries) (m12 : E.mode=12)
    {r θ : Nat→ℝ} (p : ∀ i,0<r i) (t : ∀ i,θ i∈Icc 0 Real.pi)
    (F : ∀ i, 7 ≤ i → r i=outer)
    (H : (rootChart E).outerOrder.Pairwise (fun i j=>θ i≤θ j))
    (N : ∀ i j, i<14 → j<14 → i≠j → sep (r i) (r j) (θ j-θ i)) :
    combinedAngle (r 4) (r 2)+2*Γ (r 6)+4*δ≤Real.pi := by
  have walk : walkFrom (6:Nat) diagonalShape12=some 6 := by decide +kernel
  have J := trace_le (bound:=fun a=>angle (r a.src) (r a.dst)) (trace_of_walk walk) p t
    (fun a ha=>diag_shape12_physical he m12 H N ha)
  have F7 := F 7 (by decide)
  have F8 := F 8 (by decide)
  have F9 := F 9 (by decide)
  have F11 := F 11 (by decide)
  have F12 := F 12 (by decide)
  have F13 := F 13 (by decide)
  have s (x : ℝ) : angle outer x=angle x outer := A023393ClippedCorner.angular_symm outer x
  have eq :
      traceCost (fun a=>angle (r a.src) (r a.dst)) diagonalShape12 =
       combinedAngle (r 4) (r 2)+2*Γ (r 6)+4*δ-Real.pi := by
    simp [diagonalShape12,traceCost,gapCost,F7,F8,F9,F11,F12,F13,s,combinedAngle,Γ,δ]
    ring
  rw [eq,sub_self] at J
  linarith only [J]

theorem exact_shape12_outer_fence {E : Entry} (he : E∈entries) (m12 : E.mode=12)
    {m θ : Nat→ℝ} (P : ∀ i,0<m i) (T : ∀ i,θ i∈Icc 0 Real.pi)
    (F : ∀ i, 7 ≤ i → m i=5013)
    (H : (rootChart E).outerOrder.Pairwise (fun i j=>θ i≤θ j))
    (N : ∀ i j, i<14 → j<14 → i≠j → sep (radius m i) (radius m j) (θ j-θ i))
    (U : m 4≤3195) (Y : m 2∈Icc 3013 3195) (H6 : m 6∈Icc 3740 3785) :
    m 4<3108 := by
  have p (i : Nat) : 0<radius m i := div_pos (P i) (by norm_num)
  have f (i : Nat) (hi : 7 ≤ i) : radius m i=outer := by unfold radius outer; rw [F i hi]
  have B : radius m 4≤3195/1000 := div_le_div_of_nonneg_right U (by norm_num)
  have Ym : radius m 2∈Icc (3013/1000:ℝ) (3195/1000) :=
    ⟨div_le_div_of_nonneg_right Y.1 (by norm_num),div_le_div_of_nonneg_right Y.2 (by norm_num)⟩
  have h : radius m 6∈Icc (3740/1000:ℝ) (3785/1000) :=
    ⟨div_le_div_of_nonneg_right H6.1 (by norm_num),div_le_div_of_nonneg_right H6.2 (by norm_num)⟩
  have K := special_shape12_narrowing B Ym h (actual_shape12_budget he m12 p T f H N)
  unfold radius at K
  linarith only [K]

end
end A023393OuterFence
#print axioms A023393OuterFence.combined_concave_left
#print axioms A023393OuterFence.exact_combined_rectangle
#print axioms A023393OuterFence.actual_shape12_budget
#print axioms A023393OuterFence.exact_shape12_outer_fence
