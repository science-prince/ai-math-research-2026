import V788GeometryB
import V788Physical

namespace A023393OuterFence
open Set A023393LiteralRealGateBridge A023393SignedClosureFixture
open A023393RawArcInstantiation A023393FourRaySexticFixture

noncomputable section

def outer : ℝ := 5013/1000
def Γ (x : ℝ) : ℝ := A023393RealCirculation.angle x outer
def δ : ℝ := Γ outer

theorem gamma_monotone : MonotoneOn Γ (Icc (3013/1000:ℝ) (3785/1000)) := by
  intro x hx y hy hxy
  have o2 : 2≤outer := by norm_num [outer]
  have hx0 : 0<x := by linarith only [hx.1]
  have hy0 : 0<y := by linarith only [hy.1]
  have S (z : ℝ) (hz : z ∈ Icc (3013/1000:ℝ) (3785/1000)) :
      z≤Real.sqrt (outer^2-4) := by
    have z0 : 0≤z := by linarith only [hz.1]
    rw [←Real.sqrt_sq z0]
    exact Real.sqrt_le_sqrt (((sq_le_sq₀ z0 (by norm_num)).2 hz.2).trans (by norm_num [outer]))
  have H := A023393AffineEnvelope.raw_cap_antitone_left o2 ⟨hx0,S x hx⟩ ⟨hy0,S y hy⟩ hxy
  unfold Γ A023393RealCirculation.angle
  exact Real.arccos_le_arccos (max_le_max le_rfl H)

theorem gamma_concave : ConcaveOn ℝ (Icc (3180/1000:ℝ) (3195/1000)) Γ := by
  have y2 : 2≤outer := by norm_num [outer]
  have y0 : 0<outer := by norm_num [outer]
  have Q (x : ℝ) (hx:x∈Icc (3180/1000:ℝ) (3195/1000)) :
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

theorem unordered_concave_pair {l u x y : ℝ} {f : ℝ→ℝ}
    (C : ConcaveOn ℝ (Icc l u) f) (L : l<u)
    (X : x∈Icc l u) (Y : x+y=l+u) :
    f l+f u≤f x+f y := by
  let a := (u-x)/(u-l)
  let b := (x-l)/(u-l)
  have D : 0<u-l := sub_pos.mpr L
  have A0 : 0≤a := div_nonneg (sub_nonneg.mpr X.2) D.le
  have B0 : 0≤b := div_nonneg (sub_nonneg.mpr X.1) D.le
  have A1 : a+b=1 := by
    unfold a b
    field_simp [D.ne']
    ring
  have B1 : b+a=1 := by rwa [add_comm]
  have Ax : a*l+b*u=x := by
    unfold a b
    field_simp [D.ne']
    ring
  have Ay : b*l+a*u=y := by
    have H : (a*l+b*u)+(b*l+a*u)=(a+b)*(l+u) := by ring
    rw [A1,one_mul,Ax] at H
    linarith only [H,Y]
  have e₁ := C.2 (left_mem_Icc.mpr L.le) (right_mem_Icc.mpr L.le) A0 B0 A1
  have e₂ := C.2 (left_mem_Icc.mpr L.le) (right_mem_Icc.mpr L.le) B0 A0 B1
  simp only [smul_eq_mul] at e₁ e₂
  rw [Ax] at e₁
  rw [Ay] at e₂
  have H : a*f l+b*f u+(b*f l+a*f u)=(a+b)*(f l+f u) := by ring
  rw [A1,one_mul] at H
  linarith only [e₁,e₂,H]

private theorem gate_for_actual_angle {p q k : Nat} (P : 0<p) (Q : 0<q)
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

private theorem gamma_3180 : 63891*oneTick≤Γ (3180/1000) :=
  gate_for_actual_angle (p:=3180) (q:=5013) (k:=63891) (by decide) (by decide) (by decide +kernel)
private theorem gamma_3195 : 66421*oneTick≤Γ (3195/1000) :=
  gate_for_actual_angle (p:=3195) (q:=5013) (k:=66421) (by decide) (by decide) (by decide +kernel)
private theorem gamma_3740 : 114006*oneTick≤Γ (3740/1000) :=
  gate_for_actual_angle (p:=3740) (q:=5013) (k:=114006) (by decide) (by decide) (by decide +kernel)
private theorem gamma_delta : 127851*oneTick≤δ :=
  gate_for_actual_angle (p:=5013) (q:=5013) (k:=127851) (by decide) (by decide) (by decide +kernel)

/-- A fixed exact margin of 40 angular ticks forces the true sum below 6.375. -/
theorem coupled_sum_fence {x y h : ℝ} (O : x≤y) (Y : y≤3195/1000)
    (H : h∈Icc (3740/1000:ℝ) (3785/1000))
    (budget : 2*Γ x+2*Γ y+2*Γ h+4*δ≤Real.pi) :
    x+y<6375/1000 := by
  by_contra bad
  have S : 6375/1000≤x+y := le_of_not_gt bad
  let z : ℝ := 6375/1000-y
  have bz : z∈Icc (3180/1000:ℝ) (3195/1000) :=
    ⟨by dsimp [z]; linarith only [Y],by dsimp [z]; linarith only [O,S]⟩
  have zx : z≤x := by dsimp [z]; linarith only [S]
  have hz : z∈Icc (3013/1000:ℝ) (3785/1000) :=
    ⟨by linarith only [bz.1],by linarith only [bz.2]⟩
  have hx : x∈Icc (3013/1000:ℝ) (3785/1000) :=
    ⟨by linarith only [bz.1,zx],by linarith only [O,Y]⟩
  have h0 : (3740/1000:ℝ)∈Icc (3013/1000:ℝ) (3785/1000) := by norm_num
  have hH : h∈Icc (3013/1000:ℝ) (3785/1000) := ⟨by linarith only [H.1],H.2⟩
  have R := gamma_monotone hz hx zx
  have W := gamma_monotone h0 hH H.1
  have E : z+y=(3180/1000:ℝ)+(3195/1000:ℝ) := by unfold z; ring
  have sharp := unordered_concave_pair gamma_concave (by norm_num) bz E
  have lo := gamma_3180
  have hi := gamma_3195
  have mid := gamma_3740
  have out := gamma_delta
  unfold oneTick at lo hi mid out
  linarith only [lo,hi,mid,out,sharp,R,W,budget,Real.pi_pos]

end
end A023393OuterFence
#print axioms A023393OuterFence.gamma_monotone
#print axioms A023393OuterFence.gamma_concave
#print axioms A023393OuterFence.unordered_concave_pair
#print axioms A023393OuterFence.coupled_sum_fence
