import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace ContinuousQSeed

noncomputable def seed (a x : ℝ) : ℝ :=
  a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + 2 - 6 * a

noncomputable def j1 (a x : ℝ) : ℝ :=
  3 * a * x ^ 2 + (1 - 12 * a) * x + (11 * a - 3 / 2)

noncomputable def j2 (a x : ℝ) : ℝ :=
  6 * a * x + 1 - 12 * a

noncomputable def am : ℝ := (9 - Real.sqrt 89) / 4
noncomputable def ap : ℝ := (9 + Real.sqrt 89) / 4

theorem seed_factor (a x : ℝ) :
    seed a x = 1 + (x-1)*(x-2)*(1/2 + a*(x-3)) := by
  unfold seed
  ring

@[simp] theorem seed_one (a : ℝ) : seed a 1 = 1 := by rw [seed_factor]; norm_num
@[simp] theorem seed_two (a : ℝ) : seed a 2 = 1 := by rw [seed_factor]; norm_num
@[simp] theorem seed_three (a : ℝ) : seed a 3 = 2 := by rw [seed_factor]; norm_num

theorem seed_hasDerivAt (a x : ℝ) : HasDerivAt (seed a) (j1 a x) x := by
  have h := ((((((hasDerivAt_id x).pow 3).const_mul a).add
        (((hasDerivAt_id x).pow 2).const_mul (1/2-6*a))).add
      ((hasDerivAt_id x).const_mul (11*a-3/2))).add_const (2 : ℝ)).sub_const (6*a)
  apply h.congr_deriv
  simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one, j1]
  ring

theorem j1_hasDerivAt (a x : ℝ) : HasDerivAt (j1 a) (j2 a x) x := by
  have h := ((((hasDerivAt_id x).pow 2).const_mul (3*a)).add
    ((hasDerivAt_id x).const_mul (1-12*a))).add_const (11*a-3/2)
  apply h.congr_deriv
  simp only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one, j2]
  ring

@[simp] theorem deriv_seed (a x : ℝ) : deriv (seed a) x = j1 a x := (seed_hasDerivAt a x).deriv

theorem deriv2_seed (a x : ℝ) : deriv (deriv (seed a)) x = j2 a x := by
  have h : deriv (seed a) = j1 a := funext (deriv_seed a)
  rw [h]
  exact (j1_hasDerivAt a x).deriv

theorem sqrt89_sq : Real.sqrt (89 : ℝ) ^ 2 = 89 := Real.sq_sqrt (by norm_num)
theorem sqrt89_bounds : 9 < Real.sqrt (89 : ℝ) ∧ Real.sqrt (89 : ℝ) < 10 := by
  have nn := Real.sqrt_nonneg (89 : ℝ)
  have sq := sqrt89_sq
  constructor
  · by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 9 + Real.sqrt (89 : ℝ) by positivity)
    nlinarith
  · by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt (89 : ℝ) + 10 by positivity)
    nlinarith

theorem am_bounds : -(1/4 : ℝ) < am ∧ am < 0 := by
  unfold am
  constructor <;> linarith [sqrt89_bounds.1, sqrt89_bounds.2]

theorem am_quad : 2*am^2-9*am-1 = 0 := by
  unfold am
  nlinarith [sqrt89_sq]

theorem ap_gt_two : 2 < ap := by unfold ap; linarith [sqrt89_bounds.1]

theorem quad_roots (a : ℝ) (hq : 2*a^2 - 9*a - 1 = 0) : a = am ∨ a = ap := by
  have hh : (4*a-9-Real.sqrt (89 : ℝ)) * (4*a-9+Real.sqrt (89 : ℝ)) = 0 := by
    calc
      _ = 8*(2*a^2-9*a-1) + 89 - (Real.sqrt (89 : ℝ))^2 := by ring
      _ = 0 := by rw [hq,sqrt89_sq]; ring
  rcases mul_eq_zero.mp hh with hh|hh
  · right; unfold ap; linarith
  · left; unfold am; linarith

theorem seed_delay (a x : ℝ) (ha : -(1/4 : ℝ) ≤ a) (hn : a ≤ 0) (hx : x ≤ 3) :
    (3/4 : ℝ) ≤ seed a x := by
  rw [seed_factor]
  have hb : 0 ≤ (1/2:ℝ) + a*(x-3) := by
    linarith only [mul_nonneg_of_nonpos_of_nonpos hn (sub_nonpos.mpr hx)]
  by_cases h1 : x ≤ 1
  · have hu := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1)
        (sub_nonpos.mpr (show x ≤ 2 by linarith))
    linarith only [mul_nonneg hu hb]
  by_cases h2 : 2 ≤ x
  · have hu := mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ x by linarith)) (sub_nonneg.mpr h2)
    linarith only [mul_nonneg hu hb]
  have hu := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (show (1 : ℝ) ≤ x by linarith))
      (sub_nonpos.mpr (show x ≤ 2 by linarith))
  have hb' : (1/2 : ℝ) + a*(x-3) ≤ 1 := by
    have hA := mul_nonneg (show 0 ≤ a+1/4 by linarith) (show 0 ≤ 3-x by linarith)
    have hB : ((1/4:ℝ)*(3-x)) ≤ 1/2 := by linarith
    nlinarith only [hA,hB]
  have hC := mul_nonneg_of_nonpos_of_nonpos hu (show (1/2 : ℝ)+a*(x-3)-1 ≤ 0 by linarith)
  nlinarith only [hC, sq_nonneg (x-3/2)]

theorem seed_first_match_iff (a : ℝ) :
    j1 a 3 = j1 a 2 * (1-j1 a 2) + j1 a 2 * (1-j1 a 1) ↔ 2*a^2-9*a-1=0 := by
  unfold j1
  constructor <;> intro h <;> nlinarith only [h]

theorem seed_table_matches (a : ℝ) (ha : a = am) :
    seed a 1 = 1 ∧ seed a 2 = 1 ∧ seed a 3 = seed a (3-seed a 2)+seed a (3-seed a 1) ∧
    deriv (seed a) 3 = deriv (seed a) (3-seed a 2) * (1-deriv (seed a) 2) +
      deriv (seed a) (3-seed a 1) * (1-deriv (seed a) 1) ∧
    ∀ x : ℝ, x≤3 → 0<seed a x := by
  subst a
  refine ⟨seed_one am, seed_two am, ?_, ?_, ?_⟩
  · norm_num
  · simp only [seed_one,seed_two,deriv_seed]
    convert (seed_first_match_iff am).mpr am_quad using 1
    norm_num
  · intro x hx
    have := seed_delay am x am_bounds.1.le am_bounds.2.le hx
    linarith

-- Literal displayed stock proposition, without asserting the unavailable OMA import is built.
theorem stock_literal : ∀ a : ℝ, a = (9 - Real.sqrt 89) / 4 → ∀ p : ℝ → ℝ,
    (∀ x, p x = a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + 2 - 6 * a) →
    p 1 = 1 ∧ p 2 = 1 ∧ p 3 = p (3 - p 2) + p (3 - p 1) ∧
    deriv p 3 = deriv p (3 - p 2) * (1 - deriv p 2) + deriv p (3 - p 1) * (1 - deriv p 1) ∧
    ∀ x : ℝ, x ≤ 3 → 0 < p x := by
  intro a ha p hp
  have hh : p = seed a := funext hp
  subst p
  exact seed_table_matches a ha

noncomputable def ext (a x : ℝ) : ℝ :=
  seed a (x-seed a (x-1)) + seed a (x-seed a (x-2))

noncomputable def comp1 (a t x : ℝ) : ℝ :=
  j1 a (x-seed a (x-t)) * (1-j1 a (x-t))

noncomputable def comp2 (a t x : ℝ) : ℝ :=
  j2 a (x-seed a (x-t)) * (1-j1 a (x-t))^2 -
    j1 a (x-seed a (x-t)) * j2 a (x-t)

theorem shift1 (a t x : ℝ) : HasDerivAt (fun y : ℝ => seed a (y-t)) (j1 a (x-t)) x := by
  simpa [Function.comp_def] using (seed_hasDerivAt a (x-t)).comp x ((hasDerivAt_id x).sub_const t)

theorem shift2 (a t x : ℝ) : HasDerivAt (fun y : ℝ => j1 a (y-t)) (j2 a (x-t)) x := by
  simpa [Function.comp_def] using (j1_hasDerivAt a (x-t)).comp x ((hasDerivAt_id x).sub_const t)

theorem comp1_hasDerivAt (a t x : ℝ) :
    HasDerivAt (fun y : ℝ => seed a (y-seed a (y-t))) (comp1 a t x) x := by
  exact (seed_hasDerivAt a (x-seed a (x-t))).comp x ((hasDerivAt_id x).sub (shift1 a t x))

theorem comp2_hasDerivAt (a t x : ℝ) : HasDerivAt (comp1 a t) (comp2 a t x) x := by
  unfold comp1 comp2
  have h := (j1_hasDerivAt a (x-seed a (x-t))).comp x ((hasDerivAt_id x).sub (shift1 a t x))
  have k := (hasDerivAt_const x (1 : ℝ)).sub (shift2 a t x)
  apply (h.mul k).congr_deriv
  simp only [Function.comp_apply, Pi.sub_apply, id_eq]
  ring

theorem ext_hasDerivAt (a x : ℝ) : HasDerivAt (ext a) (comp1 a 1 x + comp1 a 2 x) x :=
  (comp1_hasDerivAt a 1 x).add (comp1_hasDerivAt a 2 x)

theorem ext_deriv (a : ℝ) : deriv (ext a) = (fun x => comp1 a 1 x + comp1 a 2 x) :=
  funext (fun x => (ext_hasDerivAt a x).deriv)

theorem ext_deriv_hasDerivAt (a x : ℝ) :
    HasDerivAt (deriv (ext a)) (comp2 a 1 x + comp2 a 2 x) x := by
  rw [ext_deriv]
  exact (comp2_hasDerivAt a 1 x).add (comp2_hasDerivAt a 2 x)

theorem ext_value (a : ℝ) : ext a 3 = seed a 3 := by unfold ext; norm_num

theorem ext_match (a : ℝ) (hq : 2*a^2-9*a-1=0) : deriv (ext a) 3 = deriv (seed a) 3 := by
  rw [ext_deriv,deriv_seed]
  unfold comp1
  norm_num only [show (3:ℝ)-1=2 by norm_num, show (3:ℝ)-2=1 by norm_num, seed_two, seed_one,
    show (3:ℝ)-1=2 by norm_num]
  exact ((seed_first_match_iff a).mpr hq).symm

theorem second_jump (a : ℝ) (hq : 2*a^2-9*a-1=0) :
    deriv (deriv (ext a)) 3 - deriv (deriv (seed a)) 3 = -21*a/2 := by
  rw [(ext_deriv_hasDerivAt a 3).deriv, deriv2_seed]
  unfold comp2 j2 j1
  norm_num only [show (3:ℝ)-1=2 by norm_num, show (3:ℝ)-2=1 by norm_num, seed_one, seed_two,
    show (3:ℝ)-1=2 by norm_num]
  nlinarith only [hq]

theorem cubic_eq_seed {p : ℝ → ℝ} (a b c d : ℝ)
    (hp : ∀ x, p x = a*x^3+b*x^2+c*x+d)
    (h1 : p 1=1) (h2 : p 2=1) (h3 : p 3=2) : p = seed a := by
  have ha1 := hp 1
  have ha2 := hp 2
  have ha3 := hp 3
  rw [h1] at ha1; rw [h2] at ha2; rw [h3] at ha3
  norm_num at ha1 ha2 ha3
  have hb : b=1/2-6*a := by linarith
  have hc : c=11*a-3/2 := by linarith
  have hd : d=2-6*a := by linarith
  funext x
  rw [hp,hb,hc,hd,seed]
  ring

theorem positive_matched_cubic_unique {p : ℝ → ℝ} (a b c d : ℝ)
    (hp : ∀ x, p x = a*x^3+b*x^2+c*x+d)
    (h1 : p 1=1) (h2 : p 2=1)
    (hv : p 3=p (3-p 2)+p (3-p 1))
    (hm : deriv p 3=deriv p (3-p 2)*(1-deriv p 2)+deriv p (3-p 1)*(1-deriv p 1))
    (hpos : ∀ x ≤ 3, 0 < p x) : p = seed am := by
  have h3 : p 3=2 := by
    rw [hv,h1,h2,show (3:ℝ)-1=2 by norm_num,h2]
    norm_num
  have he := cubic_eq_seed a b c d hp h1 h2 h3
  rw [he] at hm hpos ⊢
  have hq : 2*a^2-9*a-1=0 := by
    apply (seed_first_match_iff a).mp
    simpa only [seed_one,seed_two,deriv_seed,show (3:ℝ)-1=2 by norm_num] using hm
  rcases quad_roots a hq with heq | heq
  · rw [heq]
  · have hh := hpos 0 (by norm_num)
    have hA := ap_gt_two
    rw [heq,seed] at hh
    norm_num at hh
    linarith only [hh,hA]


theorem no_cubic_matching_two_jets (a : ℝ)
    (h1 : deriv (ext a) 3 = deriv (seed a) 3)
    (h2 : deriv (deriv (ext a)) 3 = deriv (deriv (seed a)) 3) : False := by
  have hq : 2*a^2-9*a-1 = 0 := by
    apply (seed_first_match_iff a).mp
    rw [ext_deriv, deriv_seed] at h1
    unfold comp1 at h1
    norm_num only [show (3:ℝ)-1=2 by norm_num, show (3:ℝ)-2=1 by norm_num, seed_one, seed_two] at h1
    exact h1.symm
  have hj := second_jump a hq
  have hz : a = 0 := by linarith only [h2,hj]
  rw [hz] at hq
  norm_num at hq

-- The shifted and nested arguments on the first right-hand interval all stay in the seed ray.
theorem source_first_branch (f : ℝ → ℝ) (hs : ∀ x ≤ 3, f x = seed am x)
    (he : ∀ x ∈ Ioo (3:ℝ) (7/2), f x = f (x-f (x-1)) + f (x-f (x-2))) :
    ∀ x ∈ Ioo (3:ℝ) (7/2), f x = ext am x := by
  intro x hx
  have hu : x < (7/2:ℝ) := hx.2
  have h1 : x-1 ≤ 3 := by linarith
  have h2 : x-2 ≤ 3 := by linarith
  have d1 := seed_delay am (x-1) am_bounds.1.le am_bounds.2.le h1
  have d2 := seed_delay am (x-2) am_bounds.1.le am_bounds.2.le h2
  have h3 : x-seed am (x-1) ≤ 3 := by linarith
  have h4 : x-seed am (x-2) ≤ 3 := by linarith
  rw [he x hx, hs _ h1, hs _ h2, hs _ h3, hs _ h4, ext]

theorem source_junction (f : ℝ → ℝ) (hs : ∀ x ≤ 3, f x = seed am x)
    (he : ∀ x ∈ Ioo (3:ℝ) (7/2), f x = f (x-f (x-1)) + f (x-f (x-2))) :
    HasDerivAt f (j1 am 3) 3 ∧
    HasDerivWithinAt (deriv f) (j2 am 3) (Iio 3) 3 ∧
    HasDerivWithinAt (deriv f) (comp2 am 1 3+comp2 am 2 3) (Ioi 3) 3 ∧
    ¬ DifferentiableAt ℝ (deriv f) 3 := by
  have hex := source_first_branch f hs he
  have gl : f =ᶠ[𝓝[<] (3:ℝ)] seed am := by
    filter_upwards [self_mem_nhdsWithin (s:=Iio (3:ℝ))] with x hx
    exact hs x (show x < 3 from hx).le
  have hrmem : Ioo (3:ℝ) (7/2) ∈ 𝓝[>] (3:ℝ) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (show (3:ℝ) < 7/2 by norm_num)]
    exact self_mem_nhdsWithin
  have gr : f =ᶠ[𝓝[>] (3:ℝ)] ext am := by
    filter_upwards [hrmem] with x hx
    exact hex x hx
  have h3l := hs 3 le_rfl
  have h3r : f 3 = ext am 3 := h3l.trans (ext_value am).symm
  have ht : HasDerivAt (ext am) (j1 am 3) 3 :=
    (ext_hasDerivAt am 3).differentiableAt.hasDerivAt.congr_deriv
      ((ext_match am am_quad).trans (deriv_seed am 3))
  have hl : HasDerivWithinAt f (j1 am 3) (Iio 3) 3 :=
    (seed_hasDerivAt am 3).hasDerivWithinAt.congr_of_eventuallyEq gl h3l
  have hr : HasDerivWithinAt f (j1 am 3) (Ioi 3) 3 :=
    ht.hasDerivWithinAt.congr_of_eventuallyEq gr h3r
  have hf : HasDerivAt f (j1 am 3) 3 :=
    hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hl,
      (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hr⟩
  have dgl : deriv f =ᶠ[𝓝[<] (3:ℝ)] j1 am := by
    filter_upwards [self_mem_nhdsWithin (s:=Iio (3:ℝ))] with x hx
    have hfx : f =ᶠ[𝓝 x] seed am := by
      filter_upwards [Iio_mem_nhds (show x < 3 from hx)] with y hy
      exact hs y (show y < 3 from hy).le
    exact ((seed_hasDerivAt am x).congr_of_eventuallyEq hfx).deriv
  have dgr : deriv f =ᶠ[𝓝[>] (3:ℝ)] deriv (ext am) := by
    filter_upwards [hrmem] with x hx
    have hfx : f =ᶠ[𝓝 x] ext am := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hex y hy
    exact ((ext_hasDerivAt am x).congr_of_eventuallyEq hfx).deriv.trans
      (ext_hasDerivAt am x).deriv.symm
  have dhL : HasDerivWithinAt (deriv f) (j2 am 3) (Iio 3) 3 :=
    (j1_hasDerivAt am 3).hasDerivWithinAt.congr_of_eventuallyEq dgl hf.deriv
  have dhR : HasDerivWithinAt (deriv f) (comp2 am 1 3 + comp2 am 2 3) (Ioi 3) 3 :=
    (ext_deriv_hasDerivAt am 3).hasDerivWithinAt.congr_of_eventuallyEq dgr
      (hf.deriv.trans ht.deriv.symm)
  refine ⟨hf, dhL, dhR, ?_⟩
  intro hd
  have l := dhL.derivWithin (uniqueDiffWithinAt_Iio 3)
  have r := dhR.derivWithin (uniqueDiffWithinAt_Ioi 3)
  have ld := (hd.hasDerivAt.hasDerivWithinAt (s:=Iio 3)).derivWithin (uniqueDiffWithinAt_Iio 3)
  have rd := (hd.hasDerivAt.hasDerivWithinAt (s:=Ioi 3)).derivWithin (uniqueDiffWithinAt_Ioi 3)
  have hbad := second_jump am am_quad
  rw [(ext_deriv_hasDerivAt am 3).deriv, deriv2_seed] at hbad
  linarith only [l,r,ld,rd,hbad,am_bounds.2]

theorem exact_positive_jump :
    deriv (deriv (ext am)) 3 - deriv (deriv (seed am)) 3 =
      21*(Real.sqrt 89-9)/8 ∧ 0 < 21*(Real.sqrt 89-9)/8 := by
  constructor
  · rw [second_jump am am_quad, am]
    ring
  · linarith [sqrt89_bounds.1]

theorem source_deriv_continuous (f : ℝ → ℝ) (hs : ∀ x ≤ 3, f x = seed am x)
    (he : ∀ x ∈ Ioo (3:ℝ) (7/2), f x = f (x-f (x-1)) + f (x-f (x-2))) :
    ContinuousAt (deriv f) 3 := by
  have h := source_junction f hs he
  exact continuousAt_iff_continuous_left'_right'.mpr
    ⟨h.2.1.continuousWithinAt, h.2.2.1.continuousWithinAt⟩

theorem jump_four_coefficient :
    (1-j1 am 2)^2 - j1 am 2 = (119-13*Real.sqrt 89)/8 ∧
      (1-j1 am 2)^2 - j1 am 2 < 0 := by
  have hs : (119/13 : ℝ) < Real.sqrt 89 := by
    have h₀ := Real.sqrt_nonneg (89 : ℝ)
    by_contra! hh
    have hk := mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ (119/13 : ℝ) + Real.sqrt 89 by positivity)
    nlinarith only [sqrt89_sq, hk]
  have ha : (1-j1 am 2)^2 - j1 am 2 = (119-13*Real.sqrt 89)/8 := by
    unfold j1 am
    nlinarith only [sqrt89_sq]
  exact ⟨ha, by rw [ha]; linarith only [hs]⟩

#print axioms seed_factor
#print axioms seed_hasDerivAt
#print axioms j1_hasDerivAt
#print axioms am_quad
#print axioms quad_roots
#print axioms seed_delay
#print axioms seed_first_match_iff
#print axioms stock_literal
#print axioms comp1_hasDerivAt
#print axioms comp2_hasDerivAt
#print axioms ext_deriv_hasDerivAt
#print axioms ext_match
#print axioms second_jump
#print axioms cubic_eq_seed
#print axioms positive_matched_cubic_unique
#print axioms no_cubic_matching_two_jets
#print axioms source_first_branch
#print axioms source_junction
#print axioms exact_positive_jump
#print axioms source_deriv_continuous
#print axioms jump_four_coefficient

end ContinuousQSeed
