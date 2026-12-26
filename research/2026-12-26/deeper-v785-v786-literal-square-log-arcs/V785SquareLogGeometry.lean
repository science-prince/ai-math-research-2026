import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Piecewise
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace A023393ClippedCorner
noncomputable section
open Set

def g (k t : ℝ) : ℝ := Real.exp t + k * Real.exp (-t)

theorem neg_exp_deriv (x : ℝ) :
    HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
  have he : Real.exp ∘ (fun t : ℝ => -t) = (fun t : ℝ => Real.exp (-t)) := rfl
  have hh := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg' (x := x))
  rw [he,mul_neg_one] at hh
  exact hh

theorem g_deriv (k x : ℝ) :
    HasDerivAt (g k) (Real.exp x-k*Real.exp (-x)) x := by
  have he : Real.exp + (fun t : ℝ => k*Real.exp (-t)) = g k := rfl
  have hh := (Real.hasDerivAt_exp x).add ((neg_exp_deriv x).const_mul k)
  rw [he,mul_neg,← sub_eq_add_neg] at hh
  exact hh

theorem g_deriv2 (k x : ℝ) :
    HasDerivAt (fun t => Real.exp t-k*Real.exp (-t)) (g k x) x := by
  have he : Real.exp - (fun t : ℝ => k*Real.exp (-t)) =
      (fun t : ℝ => Real.exp t-k*Real.exp (-t)) := rfl
  have hh := (Real.hasDerivAt_exp x).sub ((neg_exp_deriv x).const_mul k)
  rw [he,mul_neg,sub_neg_eq_add] at hh
  exact hh

theorem g_convex {s : Set ℝ} (k : ℝ) (hs : Convex ℝ s)
    (hg : ∀ x ∈ s, 0 ≤ g k x) : ConvexOn ℝ s (g k) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun t => Real.exp t-k*Real.exp (-t)) (f'' := g k) hs
    (fun x _ => (g_deriv k x).continuousAt.continuousWithinAt)
    (fun x _ => (g_deriv k x).hasDerivWithinAt)
    (fun x _ => (g_deriv2 k x).hasDerivWithinAt)
    (fun x hx => hg x (interior_subset hx))

theorem g_mul_exp (k t : ℝ) : g k t * Real.exp t = (Real.exp t)^2+k := by
  have ht : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  rw [g,Real.exp_neg]
  field_simp [ht]

theorem clip_g_convex (k : ℝ) : ConvexOn ℝ univ (fun x => max 0 (g k x)) := by
  by_cases hk : 0 ≤ k
  · have hpos (x : ℝ) : 0 ≤ g k x :=
      add_nonneg (Real.exp_pos x).le (mul_nonneg hk (Real.exp_pos _).le)
    exact (g_convex k convex_univ (fun x _ => hpos x)).congr
      (fun x _ => (max_eq_right (hpos x)).symm)
  · have hk' : 0 < -k := neg_pos.mpr (lt_of_not_ge hk)
    let r := Real.sqrt (-k)
    let e := Real.log r
    have hr : 0 < r := Real.sqrt_pos.2 hk'
    have hr2 : r^2 = -k := Real.sq_sqrt hk'.le
    have he : Real.exp e = r := Real.exp_log hr
    have hl (x : ℝ) (hxe : x ≤ e) : g k x ≤ 0 := by
      have hh : Real.exp x ≤ r := by rw [← he]; exact Real.exp_le_exp.2 hxe
      have h2 := (sq_le_sq₀ (Real.exp_pos x).le hr.le).2 hh
      apply nonpos_of_mul_nonpos_left _ (Real.exp_pos x)
      rw [g_mul_exp]
      linarith only [hr2,h2]
    have hu (x : ℝ) (hex : e ≤ x) : 0 ≤ g k x := by
      have hh : r ≤ Real.exp x := by rw [← he]; exact Real.exp_le_exp.2 hex
      have h2 := (sq_le_sq₀ hr.le (Real.exp_pos x).le).2 hh
      apply nonneg_of_mul_nonneg_left _ (Real.exp_pos x)
      rw [g_mul_exp]
      linarith only [hr2,h2]
    have hm : Monotone (g k) := by
      intro x y hxy
      exact add_le_add (Real.exp_le_exp.2 hxy)
        (mul_le_mul_of_nonpos_left (Real.exp_le_exp.2 (neg_le_neg hxy)) (le_of_not_ge hk))
    have H := convexOn_univ_piecewise_Iic_of_antitoneOn_Iic_monotoneOn_Ici
      (e := e) (f := fun _ : ℝ => (0 : ℝ)) (g := g k)
      (convexOn_const 0 (convex_Iic e))
      (g_convex k (convex_Ici e) hu)
      (fun _ _ _ _ _ => le_rfl)
      (hm.monotoneOn _)
      (le_antisymm (hu e le_rfl) (hl e le_rfl))
    refine H.congr ?_
    intro x _
    by_cases hx : x ≤ e
    · simp [Set.piecewise,hx,max_eq_left (hl x hx)]
    · simp [Set.piecewise,hx,max_eq_right (hu x (le_of_not_ge hx))]

theorem arccos_half_range {x : ℝ} (hx : 0 ≤ x) :
    Real.arccos x ∈ Icc (0:ℝ) (Real.pi/2) :=
  ⟨Real.arccos_nonneg x, by rw [←Real.arccos_zero]; exact Real.arccos_le_arccos hx⟩

theorem concave_arccos01 : ConcaveOn ℝ (Icc (0:ℝ) 1) Real.arccos := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  have xI := arccos_half_range hx.1
  have yI := arccos_half_range hy.1
  have zI := (convex_Icc (0:ℝ) 1) hx hy hu hv huv
  have wI := (convex_Icc (0:ℝ) (Real.pi/2)) xI yI hu hv huv
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) (Real.pi/2)) : t ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans ht.1, ht.2⟩
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) (Real.pi/2)) : t ∈ Icc (0:ℝ) Real.pi :=
    ⟨ht.1, ht.2.trans (by linarith only [Real.pi_pos])⟩
  have hc := strictConcaveOn_cos_Icc.concaveOn.2
    (ha _ xI) (ha _ yI) hu hv huv
  rw [Real.cos_arccos (by linarith only [hx.1]) hx.2,
    Real.cos_arccos (by linarith only [hy.1]) hy.2] at hc
  apply (Real.strictAntiOn_cos.le_iff_ge (hb _ (arccos_half_range zI.1)) (hb _ wI)).1
  rw [Real.cos_arccos (by linarith only [zI.1]) zI.2]
  exact hc

def cosarg (a b : ℝ) : ℝ := (a^2+b^2-4)/(2*a*b)

def angular (a b : ℝ) : ℝ := Real.arccos (max 0 (cosarg a b))

theorem angular_symm (a b : ℝ) : angular a b = angular b a := by
  have H : cosarg a b = cosarg b a := by
    unfold cosarg
    rw [add_comm (a^2) (b^2),mul_assoc 2 a b,mul_assoc 2 b a,mul_comm a b]
  simp only [angular,H]

theorem angular_lower (a b : ℝ) : angular a b ≤ Real.arccos (cosarg a b) :=
  Real.arccos_le_arccos (le_max_right _ _)

theorem angular_log_concave {s : Set ℝ} {b : ℝ} (hb : 0 < b) (hs : Convex ℝ s)
    (hband : ∀ t ∈ s, |Real.exp t-b| ≤ 2) :
    ConcaveOn ℝ s (fun x => angular (Real.exp x) b) := by
  let c : ℝ → ℝ := fun x => max 0 (cosarg (Real.exp x) b)
  have hb' : b ≠ 0 := hb.ne'
  have c0 : 0 ≤ (1:ℝ)/(2*b) := by positivity
  have H : ConvexOn ℝ univ (fun t => (1/(2*b))*max 0 (g (b^2-4) t)) := by
    simpa only [smul_eq_mul] using (clip_g_convex (b^2-4)).smul c0
  have eq (t : ℝ) : (1/(2*b))*max 0 (g (b^2-4) t) = c t := by
    have G : (1/(2*b))*g (b^2-4) t = cosarg (Real.exp t) b := by
      have ht : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      rw [g,cosarg,Real.exp_neg]
      field_simp [hb',ht]
      ring
    unfold c
    by_cases hs' : 0 ≤ g (b^2-4) t
    · rw [max_eq_right hs',←G,max_eq_right (mul_nonneg c0 hs')]
    · have hn := le_of_not_ge hs'
      rw [max_eq_left hn,←G,max_eq_left (mul_nonpos_of_nonneg_of_nonpos c0 hn),mul_zero]
  have hcv : ConvexOn ℝ s c := (H.congr (fun t _ => eq t)).subset (subset_univ _) hs
  have mem (t : ℝ) (ht : t ∈ s) : c t ∈ Icc (0:ℝ) 1 := by
    have hg := hband t ht
    have hp : 0 < 2*Real.exp t*b := by positivity
    have Q : (Real.exp t-b)^2 ≤ (2:ℝ)^2 :=
      sq_le_sq.mpr (by simpa using hg)
    refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
    unfold cosarg
    refine (div_le_iff₀ hp).2 ?_
    nlinarith only [Q]
  refine ⟨hs, ?_⟩
  intro x hx y hy u v hu hv huv
  exact (concave_arccos01.2 (mem x hx) (mem y hy) hu hv huv).trans
    (Real.arccos_le_arccos (hcv.2 hx hy hu hv huv))


end
end A023393ClippedCorner


open Set
set_option maxErrors 9

namespace A023393LogAffineTransfer

theorem log_symmetric_bounds {x : ℝ} (hx : 0≤x) (hx1 : x<1) :
    2*x ≤ Real.log ((1+x)/(1-x)) ∧
      Real.log ((1+x)/(1-x)) ≤ (2*x)/(1-x^2) := by
  have L := Real.sum_range_le_log_div hx hx1 1
  have L' : x≤(1/2:ℝ)*Real.log ((1+x)/(1-x)) := by
    simpa using L
  have ax : |x|<1 := by simpa only [abs_of_nonneg hx] using hx1
  have U := Real.sum_range_sub_log_div_le ax 0
  have U' : |(1/2:ℝ)*Real.log ((1+x)/(1-x))|≤x/(1-x^2) := by
    simpa [abs_of_nonneg hx] using U
  have Uh := (le_abs_self ((1/2:ℝ)*Real.log ((1+x)/(1-x)))).trans U'
  refine ⟨by linarith only [L'], ?_⟩
  rw [mul_div_assoc]
  linarith only [Uh]

theorem log_ratio_bounds {L U : ℝ} (hL : 0<L) (hLU : L≤U) :
    let q := (U-L)/(U+L)
    2*q ≤ Real.log (U/L) ∧ Real.log (U/L) ≤ (2*q)/(1-q^2) := by
  dsimp only
  let q := (U-L)/(U+L)
  have U0 : 0<U := hL.trans_le hLU
  have S : 0<U+L := add_pos U0 hL
  have p : 0≤q := div_nonneg (sub_nonneg.mpr hLU) S.le
  have q1 : q<1 := (div_lt_one S).mpr (by linarith only [hL])
  have e : (1+q)/(1-q)=U/L := by
    have qd : 1-q≠0 := (sub_pos.mpr q1).ne'
    apply (div_eq_div_iff qd hL.ne').mpr
    change (1+(U-L)/(U+L))*L=U*(1-(U-L)/(U+L))
    field_simp [S.ne']
    ring
  simpa only [e] using log_symmetric_bounds p q1

theorem decreasing_log_secant_tangent
    {f : ℝ → ℝ} {L U R y A B D C : ℝ}
    (hL : 0<L) (hLU : L<U) (hR : 0<R) (hy : y ∈ Icc L U)
    (h : ConcaveOn ℝ (Icc (Real.log L) (Real.log U)) (fun x => f (Real.exp x)))
    (hA : A≤f L) (hB : B≤f U) (hAB : B≤A)
    (hD : 0<D) (hD0 : D≤Real.log (U/L)) (hC : Real.log (R/L)≤C) :
    A-(A-B)*((C+y/R-1)/D) ≤ f y := by
  have U0 : 0<U := hL.trans hLU
  have y0 : 0<y := hL.trans_le hy.1
  have hlogLU : Real.log L < Real.log U := Real.strictMonoOn_log hL U0 hLU
  have liy : Real.log L ≤ Real.log y := Real.strictMonoOn_log.monotoneOn hL y0 hy.1
  have lyi : Real.log y ≤ Real.log U := Real.strictMonoOn_log.monotoneOn y0 U0 hy.2
  let J := Real.log U-Real.log L
  let Y := Real.log y-Real.log L
  let t := Y/J
  have J0 : 0<J := sub_pos.mpr hlogLU
  have Y0 : 0≤Y := sub_nonneg.mpr liy
  have t0 : 0≤t := div_nonneg Y0 J0.le
  have t1 : t≤1 := (div_le_one J0).mpr (by dsimp [J,Y]; linarith only [lyi])
  have Dlo : D≤J := by
    rw [Real.log_div U0.ne' hL.ne'] at hD0
    exact hD0
  have Yupper : Y≤C+y/R-1 := by
    rw [Real.log_div hR.ne' hL.ne'] at hC
    have h' := Real.log_le_sub_one_of_pos (div_pos y0 hR)
    rw [Real.log_div y0.ne' hR.ne'] at h'
    dsimp [Y]
    linarith only [hC,h']
  have threshold : t ≤ (C+y/R-1)/D := by
    have h' := div_le_div_of_nonneg_left Y0 hD Dlo
    exact h'.trans (div_le_div_of_nonneg_right Yupper hD.le)
  have s : (1-t)+t=1 := by ring
  have Mix : (1-t)*Real.log L+t*Real.log U=Real.log y := by
    have p : t*J=Y := by dsimp only [t]; exact div_mul_cancel₀ Y J0.ne'
    calc
      _ = Real.log L+t*J := by dsimp only [J]; ring
      _ = Real.log L+Y := by rw [p]
      _ = _ := by dsimp only [Y]; ring
  have hu : 0≤1-t := sub_nonneg.mpr t1
  have hc := h.2 (show Real.log L∈_ from ⟨le_rfl,hlogLU.le⟩)
      (show Real.log U∈_ from ⟨hlogLU.le,le_rfl⟩) hu t0 s
  simp only [smul_eq_mul,Mix,Real.exp_log hL,Real.exp_log U0,Real.exp_log y0] at hc
  have b : (1-t)*A+t*B≤f y := (add_le_add (mul_le_mul_of_nonneg_left hA hu)
     (mul_le_mul_of_nonneg_left hB t0)).trans hc
  have Δ : A-B≥0 := sub_nonneg.mpr hAB
  have z := mul_le_mul_of_nonneg_left threshold Δ
  nlinarith only [b,z]

end A023393LogAffineTransfer
#print axioms A023393LogAffineTransfer.log_symmetric_bounds
#print axioms A023393LogAffineTransfer.log_ratio_bounds
#print axioms A023393LogAffineTransfer.decreasing_log_secant_tangent

open Set
set_option maxErrors 14

namespace A023393AffineEnvelope

theorem interval_endpoint_affine {f : ℝ → ℝ} {a b m k x : ℝ}
    (h : ConcaveOn ℝ (Icc a b) f)
    (hx : x ∈ Icc a b)
    (hl : m*a+k ≤ f a) (hu : m*b+k ≤ f b) :
    m*x+k ≤ f x := by
  have ab : a ≤ b := hx.1.trans hx.2
  rcases ab.eq_or_lt with e | g
  · have p : x = a := le_antisymm (hx.2.trans_eq e.symm) hx.1
    simpa only [p] using hl
  · let u : ℝ := (b-x)/(b-a)
    let v : ℝ := (x-a)/(b-a)
    have d : 0 < b-a := sub_pos.mpr g
    have up : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) d.le
    have vp : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) d.le
    have s : u+v=1 := by
      dsimp [u,v]
      field_simp [d.ne']
      ring
    have z : u*a + v*b = x := by
      dsimp [u,v]
      field_simp [d.ne']
      ring
    have H := h.2 (show a ∈ Icc a b from ⟨le_rfl,ab⟩) (show b ∈ Icc a b from ⟨ab,le_rfl⟩) up vp s
    simp only [smul_eq_mul,z] at H
    have numer : u*(m*a+k)+v*(m*b+k) = m*x+k := by
      calc
        _ = m*(u*a+v*b)+k*(u+v) := by ring
        _ = _ := by rw [z,s,mul_one]
    rw [←numer]
    exact (add_le_add (mul_le_mul_of_nonneg_left hl up)
      (mul_le_mul_of_nonneg_left hu vp)).trans H

theorem rectangle_endpoint_affine
    {f : ℝ → ℝ → ℝ} {a b c d A B C x y : ℝ}
    (h₁ : ∀ v ∈ Icc c d, ConcaveOn ℝ (Icc a b) (fun u => f u v))
    (h₂ : ∀ u ∈ Icc a b, ConcaveOn ℝ (Icc c d) (f u))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc c d)
    (ac : A*a+B*c+C ≤ f a c) (bc : A*b+B*c+C ≤ f b c)
    (ad : A*a+B*d+C ≤ f a d) (bd : A*b+B*d+C ≤ f b d) :
    A*x+B*y+C ≤ f x y := by
  have cd : c ≤ d := hy.1.trans hy.2
  have lc : A*x+(B*c+C) ≤ f x c :=
    interval_endpoint_affine (h₁ c ⟨le_rfl,cd⟩) hx (by linarith [ac]) (by linarith [bc])
  have ld : A*x+(B*d+C) ≤ f x d :=
    interval_endpoint_affine (h₁ d ⟨cd,le_rfl⟩) hx (by linarith [ad]) (by linarith [bd])
  have H : B*y+(A*x+C) ≤ f x y :=
    interval_endpoint_affine (h₂ x hx) hy (by linarith [lc]) (by linarith [ld])
  linarith only [H]

theorem compose_concave_antitone {p g : ℝ → ℝ} {s t : Set ℝ}
    (h : ConvexOn ℝ s p) (G : ConcaveOn ℝ t g) (A : AntitoneOn g t)
    (hp : ∀ x ∈ s, p x ∈ t) :
    ConcaveOn ℝ s (fun x => g (p x)) := by
  refine ⟨h.1, ?_⟩
  intro x hx y hy u v hu hv huv
  have m := G.1 (hp x hx) (hp y hy) hu hv huv
  have n := hp _ (h.1 hx hy hu hv huv)
  exact (G.2 (hp x hx) (hp y hy) hu hv huv).trans (A n m (h.2 hx hy hu hv huv))

private theorem positive_interp {x y u v : ℝ} (hx : 0<x) (hy : 0<y)
    (hu : 0≤u) (hv : 0≤v) (s : u+v=1) : 0<u*x+v*y := by
  rcases hu.eq_or_lt with q | q
  · have vv : v=1 := by linarith
    simp [←q,vv,hy]
  · exact add_pos_of_pos_of_nonneg (mul_pos q hx) (mul_nonneg hv hy.le)

theorem reciprocal_jensen {x y u v : ℝ} (hx : 0<x) (hy : 0<y)
    (hu : 0≤u) (hv : 0≤v) (s : u+v=1) :
    1/(u*x+v*y) ≤ u/x+v/y := by
  have hp := positive_interp hx hy hu hv s
  have eq : u/x+v/y-1/(u*x+v*y) = (u*v*(x-y)^2)/(x*y*(u*x+v*y)) := by
    field_simp [hx.ne',hy.ne',hp.ne']
    linear_combination (x*y)*(u+v+1)*s
  have h : 0 ≤ (u*v*(x-y)^2)/(x*y*(u*x+v*y)) :=
    div_nonneg (mul_nonneg (mul_nonneg hu hv) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hx.le hy.le) hp.le)
  linarith only [eq,h]

noncomputable def cap (x y : ℝ) : ℝ := (x^2+y^2-4)/(2*x*y)

theorem cap_symm (x y : ℝ) : cap x y = cap y x := by
  have e : x^2+y^2-4=y^2+x^2-4 := by ring
  have d : 2*x*y=2*y*x := by ring
  unfold cap
  rw [e,d]

private theorem cap_split {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    cap x y = x/(2*y) + ((y^2-4)/(2*y))*(1/x) := by
  unfold cap
  field_simp [hx.ne',hy.ne']
  ring

theorem raw_cap_convex {y : ℝ} (hy2 : 2≤y) :
    ConvexOn ℝ (Ioi 0) (fun x => cap x y) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx z hz u v hu hv s
  have hx0 : 0<x := hx
  have hz0 : 0<z := hz
  have hy : 0<y := by linarith
  have p := positive_interp hx0 hz0 hu hv s
  let d : ℝ := (y^2-4)/(2*y)
  have hd : 0≤d := div_nonneg (by nlinarith [sq_nonneg (y-2)]) (by positivity)
  have H := reciprocal_jensen hx0 hz0 hu hv s
  simp only [smul_eq_mul]
  calc
    cap (u*x+v*z) y = (u*x+v*z)/(2*y)+d*(1/(u*x+v*z)) := cap_split p hy
    _ ≤ (u*x+v*z)/(2*y)+d*(u/x+v/z) := add_le_add le_rfl (mul_le_mul_of_nonneg_left H hd)
    _ = u*cap x y+v*cap z y := by
      rw [cap_split hx0 hy, cap_split hz0 hy]
      dsimp [d]
      ring

theorem raw_cap_in_unit {x y : ℝ} (hx : 0<x) (hy : 0<y)
    (hpos : 4 ≤ x^2+y^2) (habs : |x-y|≤2) :
    cap x y ∈ Icc (0:ℝ) 1 := by
  have D : 0<2*x*y := by positivity
  have e : (x-y)^2 ≤ (2:ℝ)^2 := sq_le_sq.mpr (by simpa using habs)
  refine ⟨div_nonneg (sub_nonneg.mpr hpos) D.le, ?_⟩
  exact (div_le_iff₀ D).mpr (by nlinarith only [e])


theorem raw_stable_angle_concave {s : Set ℝ} {y : ℝ} {g : ℝ → ℝ}
    (G : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (A : AntitoneOn g (Icc (0:ℝ) 1))
    (hy : 2≤y) (hs : Convex ℝ s)
    (raw : ∀ x ∈ s, 0<x ∧ 4≤x^2+y^2 ∧ |x-y|≤2) :
    ConcaveOn ℝ s (fun x => g (cap x y)) := by
  have h' : s ⊆ Ioi 0 := fun x hx => (raw x hx).1
  apply compose_concave_antitone ((raw_cap_convex hy).subset h' hs) G A
  intro x hx
  rcases raw x hx with ⟨a,b,c⟩
  exact raw_cap_in_unit a (by linarith) b c

theorem sqrt_concave_nonneg :
    ConcaveOn ℝ (Ici (0:ℝ)) Real.sqrt := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy u v hu hv s
  have x0 : 0≤x := hx
  have y0 : 0≤y := hy
  have P : 0 ≤ u*x+v*y := add_nonneg (mul_nonneg hu x0) (mul_nonneg hv y0)
  have Q : 0 ≤ u*Real.sqrt x+v*Real.sqrt y :=
    add_nonneg (mul_nonneg hu (Real.sqrt_nonneg _)) (mul_nonneg hv (Real.sqrt_nonneg _))
  have E :
      (u+v)*(u*(Real.sqrt x)^2+v*(Real.sqrt y)^2)-(u*Real.sqrt x+v*Real.sqrt y)^2 =
      u*v*(Real.sqrt x-Real.sqrt y)^2 := by ring
  rw [s,one_mul,Real.sq_sqrt x0,Real.sq_sqrt y0] at E
  have Z := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (Real.sqrt x-Real.sqrt y))
  simp only [smul_eq_mul]
  exact (Real.le_sqrt Q P).mpr (by linarith only [E,Z])

theorem compose_convex_antitone {p g : ℝ → ℝ} {s t : Set ℝ}
    (h : ConcaveOn ℝ s p) (G : ConvexOn ℝ t g) (A : AntitoneOn g t)
    (hp : ∀ x ∈ s, p x ∈ t) :
    ConvexOn ℝ s (fun x => g (p x)) := by
  refine ⟨h.1, ?_⟩
  intro x hx y hy u v hu hv huv
  have m := G.1 (hp x hx) (hp y hy) hu hv huv
  have n := hp _ (h.1 hx hy hu hv huv)
  exact (A m n (h.2 hx hy hu hv huv)).trans (G.2 (hp x hx) (hp y hy) hu hv huv)

theorem raw_cap_antitone_left {y : ℝ} (hy : 2≤y) :
    AntitoneOn (fun x => cap x y) (Ioc 0 (Real.sqrt (y^2-4))) := by
  have y0 : 0<y := by linarith only [hy]
  have r0 : 0≤y^2-4 := by nlinarith [sq_nonneg (y-2)]
  intro x hx z hz h
  have px : 0<x := hx.1
  have pz : 0<z := hz.1
  have b : x*z ≤ y^2-4 := by
    have j := mul_le_mul h hz.2 pz.le pz.le
    have k := mul_le_mul_of_nonneg_right hz.2 (Real.sqrt_nonneg (y^2-4))
    have sqr := Real.sq_sqrt r0
    nlinarith only [j,k,sqr]
  have E : cap x y - cap z y = ((z-x)*(y^2-4-x*z))/(2*y*x*z) := by
    unfold cap
    field_simp [px.ne',pz.ne',y0.ne']
    ring
  have q : 0≤((z-x)*(y^2-4-x*z))/(2*y*x*z) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr b)) (by positivity)
  linarith only [E,q]

theorem low_square_cap_convex {s : Set ℝ} {y : ℝ} (hy : 2≤y)
    (hs : Convex ℝ s) (H : ∀ p ∈ s, 0<p ∧ p≤y^2-4) :
    ConvexOn ℝ s (fun p => cap (Real.sqrt p) y) := by
  have h₀ : s ⊆ Ici (0:ℝ) := fun p hp => (H p hp).1.le
  have h₁ : Ioc 0 (Real.sqrt (y^2-4)) ⊆ Ioi (0:ℝ) := fun _ hx => hx.1
  have A := (raw_cap_convex hy).subset h₁ (convex_Ioc _ _)
  apply compose_convex_antitone (sqrt_concave_nonneg.subset h₀ hs) A (raw_cap_antitone_left hy)
  intro p hp
  exact ⟨Real.sqrt_pos.2 (H p hp).1,Real.sqrt_le_sqrt (H p hp).2⟩

theorem low_square_angle_concave {s : Set ℝ} {y : ℝ} {g : ℝ → ℝ}
    (G : ConcaveOn ℝ (Icc (0:ℝ) 1) g) (A : AntitoneOn g (Icc (0:ℝ) 1))
    (hy : 2≤y) (hs : Convex ℝ s)
    (H : ∀ p ∈ s, 0<p ∧ p≤y^2-4 ∧ 4≤p+y^2 ∧ |Real.sqrt p-y|≤2) :
    ConcaveOn ℝ s (fun p => g (cap (Real.sqrt p) y)) := by
  apply compose_concave_antitone (low_square_cap_convex hy hs (fun p hp => ⟨(H p hp).1,(H p hp).2.1⟩)) G A
  intro p hp
  rcases H p hp with ⟨p0,_p1,hpos,hab⟩
  exact raw_cap_in_unit (Real.sqrt_pos.2 p0) (by linarith) (by simpa only [Real.sq_sqrt p0.le] using hpos) hab


end A023393AffineEnvelope
#print axioms A023393AffineEnvelope.interval_endpoint_affine
#print axioms A023393AffineEnvelope.rectangle_endpoint_affine
#print axioms A023393AffineEnvelope.compose_concave_antitone
#print axioms A023393AffineEnvelope.reciprocal_jensen
#print axioms A023393AffineEnvelope.raw_stable_angle_concave

#print axioms A023393AffineEnvelope.sqrt_concave_nonneg
#print axioms A023393AffineEnvelope.raw_cap_antitone_left
#print axioms A023393AffineEnvelope.low_square_cap_convex
#print axioms A023393AffineEnvelope.low_square_angle_concave


namespace A023393AffineEnvelope

theorem cap_mono_right_sorted {x y Y : ℝ} (xpos : 0<x) (hxy : x≤y) (hyY : y≤Y) :
    cap x y≤cap x Y := by
  have y0 := xpos.trans_le hxy
  have Y0 := y0.trans_le hyY
  have q : x^2≤y*Y := by
    have m := mul_le_mul hxy (hxy.trans hyY) xpos.le y0.le
    simpa only [pow_two] using m
  have E : cap x Y-cap x y = ((Y-y)*(y*Y+4-x^2))/(2*x*y*Y) := by
    unfold cap
    field_simp [xpos.ne',y0.ne',Y0.ne']
    ring
  have hn : 0≤y*Y+4-x^2 := by linarith only [q]
  have Z : 0≤((Y-y)*(y*Y+4-x^2))/(2*x*y*Y) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hyY) hn) (by positivity)
  linarith only [E,Z]

theorem convex_cap_bounded_by_endpoints {a b x y : ℝ} (a0 : 0<a) (y2 : 2≤y)
    (hx : x∈Icc a b) : cap x y≤max (cap a y) (cap b y) := by
  have H := (raw_cap_convex y2).subset (show Icc a b⊆Ioi (0:ℝ) from
      fun u hu=>a0.trans_le hu.1) (convex_Icc _ _)
  have J : ConcaveOn ℝ (Icc a b) (fun u => -cap u y) := by
    refine ⟨H.1,?_⟩
    intro x hx z hz u v hu hv s
    have E := H.2 hx hz hu hv s
    simp only [smul_eq_mul] at E ⊢
    linarith only [E]
  let c := max (cap a y) (cap b y)
  have h := interval_endpoint_affine J (x:=x) (m:=0) (k:= -c) hx
    (by simpa only [zero_mul,zero_add] using neg_le_neg (le_max_left (cap a y) (cap b y)))
    (by simpa only [zero_mul,zero_add] using neg_le_neg (le_max_right (cap a y) (cap b y)))
  simp only [zero_mul,zero_add] at h
  exact neg_le_neg_iff.mp h

theorem flat_sorted_angle_bound {g : ℝ→ℝ} (anti : Antitone g) {a b x y U q : ℝ}
    (a0 : 0<a) (u2 : 2≤U) (hx : x∈Icc a b) (hxy : x≤y) (hU : y≤U)
    (q0 : 0≤q) (qA : cap a U≤q) (qB : cap b U≤q) :
    g q≤g (max 0 (cap x y)) := by
  apply anti
  exact max_le q0 ((cap_mono_right_sorted (a0.trans_le hx.1) hxy hU).trans
    ((convex_cap_bounded_by_endpoints a0 u2 hx).trans (max_le qA qB)))

private theorem raw_box_conditions {a b c d x y : ℝ}
    (A : 2≤a) (C : 2≤c) (B : b-c≤2) (D : d-a≤2)
    (hx : x∈Icc a b) (hy : y∈Icc c d) :
    0<x ∧ 0<y ∧ 4≤x^2+y^2 ∧ |x-y|≤2 := by
  have ex : 2≤x := A.trans hx.1
  have ey : 2≤y := C.trans hy.1
  have p : (2:ℝ)^2≤x^2 := (sq_le_sq₀ zero_le_two (zero_le_two.trans ex)).2 ex
  have q : (2:ℝ)^2≤y^2 := (sq_le_sq₀ zero_le_two (zero_le_two.trans ey)).2 ey
  refine ⟨zero_lt_two.trans_le ex, zero_lt_two.trans_le ey,by linarith only [p,q], ?_⟩
  apply abs_le.2
  exact ⟨by linarith only [hx.1,hy.2,D],by linarith only [hx.2,hy.1,B]⟩

theorem raw_stable_rectangle_clipped {g : ℝ→ℝ} (co : ConcaveOn ℝ (Icc (0:ℝ) 1) g)
    (anti : AntitoneOn g (Icc (0:ℝ) 1)) {a b c d A B C x y : ℝ}
    (a2 : 2≤a) (c2 : 2≤c) (gap1 : b-c≤2) (gap2 : d-a≤2)
    (hx : x∈Icc a b) (hy : y∈Icc c d)
    (h00 : A*a+B*c+C≤g (cap a c))
    (h01 : A*a+B*d+C≤g (cap a d))
    (h10 : A*b+B*c+C≤g (cap b c))
    (h11 : A*b+B*d+C≤g (cap b d)) :
    A*x+B*y+C≤g (max 0 (cap x y)) := by
  have C1 (v : ℝ) (hv : v∈Icc c d) : ConcaveOn ℝ (Icc a b) (fun u => g (cap u v)) := by
    apply raw_stable_angle_concave co anti (c2.trans hv.1) (convex_Icc _ _)
    intro u hu
    have J := raw_box_conditions a2 c2 gap1 gap2 hu hv
    exact ⟨J.1,J.2.2.1,J.2.2.2⟩
  have C2 (u : ℝ) (hu : u∈Icc a b) : ConcaveOn ℝ (Icc c d) (fun v => g (cap u v)) := by
    have J : ConcaveOn ℝ (Icc c d) (fun v => g (cap v u)) := by
      apply raw_stable_angle_concave co anti (a2.trans hu.1) (convex_Icc _ _)
      intro v hv
      have K := raw_box_conditions a2 c2 gap1 gap2 hu hv
      exact ⟨K.2.1,by simpa only [add_comm] using K.2.2.1,
        by simpa only [abs_sub_comm] using K.2.2.2⟩
    refine J.congr ?_
    intro v _
    exact congrArg g (cap_symm v u)
  have R := rectangle_endpoint_affine C1 C2 hx hy h00 h10 h01 h11
  have Z := raw_box_conditions a2 c2 gap1 gap2 hx hy
  have H := (raw_cap_in_unit Z.1 Z.2.1 Z.2.2.1 Z.2.2.2).1
  simpa only [max_eq_right H] using R

theorem p_box_from_affine_sides {f : ℝ→ℝ→ℝ} {a b c d x y A B C m₀ k₀ m₁ k₁ : ℝ}
    (h : ∀ y∈Icc c d, ConcaveOn ℝ (Icc a b) (fun p=>f p y))
    (hx : x∈Icc a b) (hy : y∈Icc c d)
    (lo : ∀ t∈Icc c d,m₀*t+k₀≤f a t)
    (hi : ∀ t∈Icc c d,m₁*t+k₁≤f b t)
    (h00 : A*a+B*c+C≤m₀*c+k₀)
    (h01 : A*a+B*d+C≤m₀*d+k₀)
    (h10 : A*b+B*c+C≤m₁*c+k₁)
    (h11 : A*b+B*d+C≤m₁*d+k₁) :
    A*x+B*y+C≤f x y := by
  have cy : c≤d := hy.1.trans hy.2
  have S1 := interval_endpoint_affine (concaveOn_const (0:ℝ) (convex_Icc c d))
    (x:=y) (m:=B-m₀) (k:=A*a+C-k₀) hy (by linarith only [h00]) (by linarith only [h01])
  have S2 := interval_endpoint_affine (concaveOn_const (0:ℝ) (convex_Icc c d))
    (x:=y) (m:=B-m₁) (k:=A*b+C-k₁) hy (by linarith only [h10]) (by linarith only [h11])
  have L : A*a+B*y+C≤f a y := (show A*a+B*y+C≤m₀*y+k₀ by linarith only [S1]).trans (lo y hy)
  have R : A*b+B*y+C≤f b y := (show A*b+B*y+C≤m₁*y+k₁ by linarith only [S2]).trans (hi y hy)
  have E := interval_endpoint_affine (h y hy) hx (m:=A) (k:=B*y+C)
    (by linarith only [L]) (by linarith only [R])
  linarith only [E]

end A023393AffineEnvelope
#print axioms A023393AffineEnvelope.cap_mono_right_sorted
#print axioms A023393AffineEnvelope.convex_cap_bounded_by_endpoints
#print axioms A023393AffineEnvelope.flat_sorted_angle_bound
#print axioms A023393AffineEnvelope.raw_stable_rectangle_clipped
#print axioms A023393AffineEnvelope.p_box_from_affine_sides

namespace A023393SquareLogInstantiation
open Set
open A023393ClippedCorner
open A023393LogAffineTransfer
open A023393AffineEnvelope

noncomputable section

def midpoint (l u : ℝ) : ℝ := (l+u)/2
def ratioLower (l u : ℝ) : ℝ := 2*((u-l)/(u+l))
def ratioUpper (l u : ℝ) : ℝ := let z := (u-l)/(u+l); 2*z/(1-z^2)

def logSlope (l u a b : ℝ) : ℝ :=
  if l=u then 0 else -(a-b)/(midpoint l u*ratioLower l u)

def logIntercept (l u a b : ℝ) : ℝ :=
  if l=u then a else a-(a-b)*((ratioUpper l (midpoint l u)-1)/ratioLower l u)

theorem log_affine_value {l u a b y : ℝ} (E : l≠u) :
    logSlope l u a b*y+logIntercept l u a b =
    a-(a-b)*((ratioUpper l (midpoint l u)+y/midpoint l u-1)/ratioLower l u) := by
  simp only [logSlope,logIntercept,if_neg E,div_eq_mul_inv,mul_inv_rev]
  ring

theorem log_contact_side_bound {l u x y a b : ℝ}
    (l0 : 0<l) (lu : l≤u) (x0 : 0<x) (yBox : y∈Icc l u)
    (gl : x-l≤2) (gu : u-x≤2)
    (ha : a≤angular x l) (hb : b≤angular x u) (hdec : b≤a) :
    logSlope l u a b*y+logIntercept l u a b≤angular x y := by
  rcases lu.eq_or_lt with E | G
  · have ye : y=l := le_antisymm (yBox.2.trans_eq E.symm) yBox.1
    rw [ye]
    simpa only [logSlope,logIntercept,if_pos E,zero_mul,zero_add] using ha
  · have U0 : 0<u := l0.trans G
    have R0 : 0<midpoint l u := by unfold midpoint; positivity
    have RL : l≤midpoint l u := by unfold midpoint; linarith only [G]
    have Dr : 0<ratioLower l u := by
      unfold ratioLower
      exact mul_pos zero_lt_two (div_pos (sub_pos.mpr G) (add_pos U0 l0))
    have logD : ratioLower l u≤Real.log (u/l) := (log_ratio_bounds l0 G.le).1
    have logC : Real.log (midpoint l u/l)≤ratioUpper l (midpoint l u) :=
      (log_ratio_bounds l0 RL).2
    have H := angular_log_concave x0 (convex_Icc (Real.log l) (Real.log u)) (fun t ht => by
      have fL := Real.exp_le_exp.mpr ht.1
      have fU := Real.exp_le_exp.mpr ht.2
      rw [Real.exp_log l0] at fL
      rw [Real.exp_log U0] at fU
      exact abs_le.2 ⟨by linarith only [fL,gl],by linarith only [fU,gu]⟩)
    have H' : ConcaveOn ℝ (Icc (Real.log l) (Real.log u)) (fun t=>angular x (Real.exp t)) :=
      H.congr (fun t _=>angular_symm (Real.exp t) x)
    rw [log_affine_value G.ne]
    exact decreasing_log_secant_tangent l0 G R0 yBox H' ha hb hdec Dr logD logC

theorem square_log_arc_envelope {a b l u s y A B C a₀ a₁ b₀ b₁ : ℝ}
    (a0 : 0<a) (aB : a≤b) (l2 : 2≤l)
    (gl : b-l≤2) (gu : u-a≤2)
    (sum : 4≤a^2+l^2) (antiCap : b^2≤l^2-4)
    (sx : s∈Icc (a^2) (b^2)) (sy : y∈Icc l u)
    (La : a₀≤angular a l) (Ua : a₁≤angular a u) (decA : a₁≤a₀)
    (Lb : b₀≤angular b l) (Ub : b₁≤angular b u) (decB : b₁≤b₀)
    (v00 : A*(a^2)+B*l+C≤logSlope l u a₀ a₁*l+logIntercept l u a₀ a₁)
    (v01 : A*(a^2)+B*u+C≤logSlope l u a₀ a₁*u+logIntercept l u a₀ a₁)
    (v10 : A*(b^2)+B*l+C≤logSlope l u b₀ b₁*l+logIntercept l u b₀ b₁)
    (v11 : A*(b^2)+B*u+C≤logSlope l u b₀ b₁*u+logIntercept l u b₀ b₁) :
    A*s+B*y+C≤angular (Real.sqrt s) y := by
  have b0 := a0.trans_le aB
  have l0 : 0<l := zero_lt_two.trans_le l2
  have lu := sy.1.trans sy.2
  have base (z : ℝ) (hz : z∈Icc l u) :
      ConcaveOn ℝ (Icc (a^2) (b^2)) (fun p => angular (Real.sqrt p) z) := by
    have Z2 : 2≤z := l2.trans hz.1
    have Z0 := l0.trans_le hz.1
    have Zsquare : l^2≤z^2 := (sq_le_sq₀ l0.le Z0.le).2 hz.1
    have Q (p : ℝ) (hp : p∈Icc (a^2) (b^2)) :
        0<p ∧ p≤z^2-4 ∧ 4≤p+z^2 ∧ |Real.sqrt p-z|≤2 := by
      have P0 : 0<p := (sq_pos_of_pos a0).trans_le hp.1
      have w0 : a≤Real.sqrt p := by rw [←Real.sqrt_sq a0.le]; exact Real.sqrt_le_sqrt hp.1
      have w1 : Real.sqrt p≤b := by rw [←Real.sqrt_sq b0.le]; exact Real.sqrt_le_sqrt hp.2
      have L : |Real.sqrt p-z|≤2 :=
        abs_le.mpr ⟨by linarith only [w0,hz.2,gu],by linarith only [w1,hz.1,gl]⟩
      exact ⟨P0,by linarith only [hp.2,Zsquare,antiCap],by linarith only [hp.1,Zsquare,sum],L⟩
    have H := low_square_angle_concave (y:=z) concave_arccos01
      (fun _ _ _ _ D=>Real.arccos_le_arccos D) Z2 (convex_Icc _ _) Q
    apply H.congr
    intro p hp
    have E := Q p hp
    have H0 := raw_cap_in_unit (Real.sqrt_pos.2 E.1) Z0 (by simpa only [Real.sq_sqrt E.1.le] using E.2.2.1) E.2.2.2
    change Real.arccos (cap (Real.sqrt p) z)=Real.arccos (max 0 (cap (Real.sqrt p) z))
    rw [max_eq_right H0.1]
  have LA (t : ℝ) (ht : t∈Icc l u) :
      logSlope l u a₀ a₁*t+logIntercept l u a₀ a₁≤angular (Real.sqrt (a^2)) t := by
    rw [Real.sqrt_sq a0.le]
    exact log_contact_side_bound l0 lu a0 ht (by linarith only [aB,gl]) gu La Ua decA
  have LB (t : ℝ) (ht : t∈Icc l u) :
      logSlope l u b₀ b₁*t+logIntercept l u b₀ b₁≤angular (Real.sqrt (b^2)) t := by
    rw [Real.sqrt_sq b0.le]
    exact log_contact_side_bound l0 lu b0 ht gl (by linarith only [aB,gu]) Lb Ub decB
  exact p_box_from_affine_sides base sx sy LA LB v00 v01 v10 v11

end
end A023393SquareLogInstantiation
#print axioms A023393SquareLogInstantiation.log_affine_value
#print axioms A023393SquareLogInstantiation.log_contact_side_bound
#print axioms A023393SquareLogInstantiation.square_log_arc_envelope
