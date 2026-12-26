import V796OuterFence

namespace A023393CoarseFlat
open Set A023393LiteralRealGateBridge A023393SignedClosureFixture
open A023393FourRaySexticFixture A023393RawArcInstantiation A023393AffineEnvelope

noncomputable section

theorem small_upper_argument {x u y : ℝ} (hx : 0<x) (hxu : x≤u) (hy : 0<y)
    (hy2 : y≤2) : cap x y≤cap u y := by
  have hu : 0<u := hx.trans_le hxu
  have H : y^2≤(2:ℝ)^2 := (sq_le_sq₀ hy.le (by norm_num)).2 hy2
  have M : 0≤x*u+4-y^2 := by
    have E : 0≤x*u := mul_nonneg hx.le hu.le
    linarith only [E,H]
  have Q : cap u y-cap x y=(u-x)*(x*u+4-y^2)/(2*y*x*u) := by
    unfold cap
    field_simp [hx.ne',hu.ne',hy.ne']
    ring
  have Z : 0≤(u-x)*(x*u+4-y^2)/(2*y*x*u) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hxu) M) (by positivity)
  linarith only [Q,Z]

theorem max_endpoint_any_upper {a b x y : ℝ}
    (a0 : 0<a) (y0 : 0<y) (X : x∈Icc a b) :
    cap x y≤max (cap a y) (cap b y) := by
  by_cases hy2 : 2≤y
  · exact convex_cap_bounded_by_endpoints a0 hy2 X
  · exact (small_upper_argument (a0.trans_le X.1) X.2 y0 (le_of_not_ge hy2)).trans (le_max_right _ _)

theorem sorted_cap_rectangle {a b x y z : ℝ}
    (a0 : 0<a) (z0 : 0<z) (X : x∈Icc a b)
    (R : x≤y) (T : y≤z) :
    cap x y≤max (cap a z) (cap b z) := by
  exact (cap_mono_right_sorted (a0.trans_le X.1) R T).trans (max_endpoint_any_upper a0 z0 X)

def pointOK (a y k : Nat) : Bool :=
  goodGate (max 0 (rawQNum a y)) (rawQDen a y) k

private theorem point_gate_sound {a y k : Nat} (A : 0<a) (Y : 0<y)
    (G : pointOK a y k=true) :
    (k:ℝ)*oneTick≤Real.arccos (max 0 (cap (μ a) (μ y))) := by
  have F := gate_scaled_cosine G
  have H := gate_reflects_exact _ _ _ G
  have U : 0≤((max 0 (rawQNum a y):Int):ℝ)/(rawQDen a y:ℝ) := by
    apply div_nonneg _ (Int.cast_pos.mpr H.2.1).le
    exact_mod_cast H.1
  have W : cap (μ a) (μ y)≤((max 0 (rawQNum a y):Int):ℝ)/(rawQDen a y:ℝ) := by
    rw [cap_at_milli A Y]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0:Int) (rawQNum a y))
      (Int.cast_pos.mpr H.2.1).le
  have R := tick_range H.2.2.1
  have J := Real.arccos_le_arccos ((max_le U W).trans F)
  rw [Real.arccos_cos R.1 R.2] at J
  have E : ((Int.ofNat k:Int):ℝ)=(k:ℝ) := Int.cast_natCast _
  simpa only [scale,E] using J

structure Bound where
  lower : Nat
  upper : Nat
  partner : Nat
  ticks : Nat

def boundOK (a : Bound) : Bool :=
  decide (0<a.lower ∧ a.lower≤a.upper ∧ 0<a.partner) &&
  ((decide (a.ticks=0)) || (pointOK a.lower a.partner a.ticks && pointOK a.upper a.partner a.ticks))

theorem actual_flat_bound {b : Bound} (H : boundOK b=true) {x y : ℝ}
    (X : x∈Icc (μ b.lower) (μ b.upper))
    (Ord : x≤y) (U : y≤μ b.partner) :
    (b.ticks:ℝ)*oneTick≤A023393RealCirculation.angle x y := by
  have V := Bool.and_eq_true_iff.mp H
  obtain ⟨L,LU,Y⟩ : 0<b.lower ∧ b.lower≤b.upper ∧ 0<b.partner := of_decide_eq_true V.1
  rcases Bool.or_eq_true_iff.mp V.2 with h | p
  · have Z : b.ticks=0 := of_decide_eq_true h
    rw [Z]
    simpa only [Nat.cast_zero,zero_mul,A023393RealCirculation.angle] using
      Real.arccos_nonneg (max 0 (A023393RealCirculation.cap x y))
  · have g := Bool.and_eq_true_iff.mp p
    have a := point_gate_sound L Y g.1
    have b' := point_gate_sound (L.trans_le LU) Y g.2
    have p0 : 0<μ b.lower := div_pos (Nat.cast_pos.mpr L) (by norm_num)
    have h0 : 0<μ b.partner := div_pos (Nat.cast_pos.mpr Y) (by norm_num)
    have R := sorted_cap_rectangle p0 h0 X Ord U
    have R' := Real.arccos_le_arccos (max_le_max (le_rfl (a:=(0:ℝ))) R)
    change _≤Real.arccos (max 0 (cap x y))
    apply le_trans _ R'
    rcases le_total (cap (μ b.lower) (μ b.partner)) (cap (μ b.upper) (μ b.partner)) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

end
end A023393CoarseFlat
#print axioms A023393CoarseFlat.sorted_cap_rectangle
#print axioms A023393CoarseFlat.actual_flat_bound
