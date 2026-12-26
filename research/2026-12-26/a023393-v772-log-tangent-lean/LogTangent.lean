import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
