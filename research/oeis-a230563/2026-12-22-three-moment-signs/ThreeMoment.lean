import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

open scoped Topology
open Set
namespace ThreeMoment

noncomputable def prim (p t : ℝ) : ℝ := if p = 0 then Real.log t else t ^ p / p

lemma prim_hasDerivAt {p t : ℝ} (ht : 0 < t) :
    HasDerivAt (prim p) (t ^ (p - 1)) t := by
  by_cases hp : p = 0
  · subst p
    have hfun : prim 0 = Real.log := by funext x; simp [prim]
    rw [hfun]
    simpa [Real.rpow_neg, Real.rpow_one, ht.le] using Real.hasDerivAt_log ht.ne'
  · have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).div_const p
    have hfun : prim p = fun x => x ^ p / p := by funext x; simp [prim, hp]
    rw [hfun]
    simpa [mul_div_cancel_left₀, hp] using h

private lemma increase_on_interval {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hp : ∀ t ∈ Ioo a b, 0 < f' t) :
    f a < f b := by
  have hc : ContinuousOn f (Icc a b) := fun t ht => (h t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f f' hab hc (fun t ht => h t (Ioo_subset_Icc_self ht))
  have hh : 0 * (b-a) < f b-f a := (lt_div_iff₀ (sub_pos.mpr hab)).mp (he ▸ hp t ht)
  rw [zero_mul] at hh
  exact sub_pos.mp hh

lemma prim_increasing {p a b : ℝ} (ha : 0 < a) (hab : a < b) : prim p a < prim p b := by
  apply increase_on_interval hab (f' := fun t => t ^ (p - 1))
  · intro t ht
    exact prim_hasDerivAt (ha.trans_le ht.1)
  · intro t ht
    exact Real.rpow_pos_of_pos (ha.trans ht.1) _

lemma deriv2_rpow {p t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s : ℝ => s ^ p)) t = p * (p - 1) * t ^ (p - 2) := by
  have he : deriv (fun s : ℝ => s ^ p) =ᶠ[nhds t] fun s : ℝ => p * s ^ (p - 1) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl (show 0 < s from hs).ne')).deriv
  rw [he.deriv_eq]
  rw [((Real.hasDerivAt_rpow_const (p := p-1) (Or.inl ht.ne')).const_mul p).deriv]
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

theorem strict_rpow_convex {p : ℝ} (hp : p < 0 ∨ 1 < p) :
    StrictConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ p) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi _)
  · exact fun t ht => (Real.hasDerivAt_rpow_const (p := p) (Or.inl (show 0 < t from ht).ne')).continuousAt.continuousWithinAt
  · intro t ht
    change 0 < deriv (deriv (fun x : ℝ => x ^ p)) t
    rw [deriv2_rpow (show 0 < t from ht)]
    have hp' : 0 < p * (p - 1) := by
      rcases hp with hp|hp
      · exact mul_pos_of_neg_of_neg hp (by linarith)
      · exact mul_pos (by linarith) (by linarith)
    exact mul_pos hp' (Real.rpow_pos_of_pos (show 0 < t from ht) _)

theorem strict_rpow_concave {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    StrictConcaveOn ℝ (Ioi 0) (fun x : ℝ => x ^ p) := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi _)
  · exact fun t ht => (Real.hasDerivAt_rpow_const (p := p) (Or.inl (show 0 < t from ht).ne')).continuousAt.continuousWithinAt
  · intro t ht
    change deriv (deriv (fun x : ℝ => x ^ p)) t < 0
    rw [deriv2_rpow (show 0 < t from ht)]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (by linarith)) (Real.rpow_pos_of_pos (show 0 < t from ht) _)

noncomputable def chord (f : ℝ → ℝ) (u v t : ℝ) : ℝ :=
  f u + (f v - f u) * (t-u) / (v-u)

lemma convex_left {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ioi 0) f)
    {u v t : ℝ} (ht : 0 < t) (htu : t < u) (huv : u < v) : chord f u v t < f t := by
  have hp := hf.slope_strict_mono_adjacent (show t ∈ Ioi 0 from ht)
      (show v ∈ Ioi 0 from ht.trans (htu.trans huv)) htu huv
  have hs := (div_lt_div_iff₀ (sub_pos.mpr htu) (sub_pos.mpr huv)).mp hp
  rw [chord, ← lt_sub_iff_add_lt']
  apply (div_lt_iff₀ (sub_pos.mpr huv)).mpr
  nlinarith only [hs]

lemma convex_right {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ioi 0) f)
    {u v t : ℝ} (hu : 0 < u) (huv : u < v) (hvt : v < t) : chord f u v t < f t := by
  have hp := hf.slope_strict_mono_adjacent (show u ∈ Ioi 0 from hu)
      (show t ∈ Ioi 0 from hu.trans (huv.trans hvt)) huv hvt
  have hs := (div_lt_div_iff₀ (sub_pos.mpr huv) (sub_pos.mpr hvt)).mp hp
  rw [chord, ← lt_sub_iff_add_lt']
  apply (div_lt_iff₀ (sub_pos.mpr huv)).mpr
  nlinarith only [hs]

lemma convex_middle {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ioi 0) f)
    {u v t : ℝ} (hu : 0 < u) (hut : u < t) (htv : t < v) : f t < chord f u v t := by
  have hp := hf.slope_strict_mono_adjacent (show u ∈ Ioi 0 from hu)
      (show v ∈ Ioi 0 from hu.trans (hut.trans htv)) hut htv
  have hs := (div_lt_div_iff₀ (sub_pos.mpr hut) (sub_pos.mpr htv)).mp hp
  rw [chord, ← sub_lt_iff_lt_add']
  apply (lt_div_iff₀ (sub_pos.mpr (hut.trans htv))).mpr
  nlinarith only [hs]

noncomputable def alternating (a b c d e f p : ℝ) : ℝ :=
    (prim p b - prim p a) - (prim p d - prim p c) + (prim p f - prim p e)

/-- After two exact equalities the normalized power-sum difference is strictly signed
    according to the strict chord convexity of the third transformed power. -/
theorem alternating_signed {a b c d e f p q r k : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hde : d ≤ e) (hef : e < f)
    (hpq : p < q)
    (hcv : StrictConvexOn ℝ (Ioi 0) (fun x : ℝ => k * x ^ ((r-p)/(q-p))))
    (hpa : alternating a b c d e f p = 0) (hqa : alternating a b c d e f q = 0) :
    0 < k * alternating a b c d e f r := by
  let phi (x : ℝ) := x ^ (q-p)
  let G (x : ℝ) := k * x ^ ((r-p)/(q-p))
  let u := phi c
  let v := phi d
  have hc : 0 < c := lt_of_lt_of_le (ha.trans hab) hbc
  have hu : 0 < u := Real.rpow_pos_of_pos hc _
  have hmon : ∀ x y : ℝ, 0 < x → x < y → phi x < phi y := fun x y hx hxy =>
    Real.rpow_lt_rpow hx.le hxy (sub_pos.mpr hpq)
  have huv : u < v := hmon c d hc hcd
  let M := (G v - G u) / (v-u)
  let B := G u - M * u
  let J (x : ℝ) := k * prim r x - M * prim q x - B * prim p x
  let J' (x : ℝ) := x ^ (p-1) * (G (phi x) - chord G u v (phi x))
  have hJ (x : ℝ) (hx : 0 < x) : HasDerivAt J (J' x) x := by
    have hd := (((prim_hasDerivAt (p := r) hx).const_mul k).sub
      ((prim_hasDerivAt (p := q) hx).const_mul M)).sub
      ((prim_hasDerivAt (p := p) hx).const_mul B)
    have h1 : x ^ (p-1) * x ^ (r-p) = x ^ (r-1) := by
      rw [← Real.rpow_add hx, show p-1+(r-p)=r-1 by ring]
    have h2 : x ^ (p-1) * phi x = x ^ (q-1) := by
      dsimp [phi]
      rw [← Real.rpow_add hx, show p-1+(q-p)=q-1 by ring]
    have hp : (phi x) ^ ((r-p)/(q-p)) = x ^ (r-p) := by
      dsimp [phi]
      rw [← Real.rpow_mul hx.le]
      congr 1
      field_simp [sub_ne_zero.mpr hpq.ne']
    have he : J' x = k * x^(r-1) - M*x^(q-1) - B*x^(p-1) := by
      change x^(p-1) * (k * (phi x) ^ ((r-p)/(q-p)) - chord G u v (phi x)) = _
      rw [hp]
      unfold chord M B
      simp only [div_eq_mul_inv]
      linear_combination k*h1 - ((G v-G u)*(v-u)⁻¹)*h2
    rw [he]
    exact hd
  have hpos (x : ℝ) (hx : 0 < x) (hs : phi x < u ∨ v < phi x) : 0 < J' x := by
    apply mul_pos (Real.rpow_pos_of_pos hx _)
    apply sub_pos.mpr
    rcases hs with hs|hs
    · exact convex_left hcv (Real.rpow_pos_of_pos hx _) hs huv
    · exact convex_right hcv hu huv hs
  have hneg (x : ℝ) (hx : u < phi x) (hy : phi x < v) (hx₀ : 0 < x) : J' x < 0 := by
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx₀ _) (sub_neg.mpr (convex_middle hcv hu hx hy))
  have ha' : J a < J b := increase_on_interval hab
    (fun x hx => hJ x (ha.trans_le hx.1))
    (fun x hx => hpos x (ha.trans hx.1) (Or.inl (hmon x c (ha.trans hx.1) (hx.2.trans_le hbc))))
  have he' : J e < J f := increase_on_interval hef
    (fun x hx => hJ x (ha.trans_le (hab.le.trans (hbc.trans (hcd.le.trans (hde.trans hx.1))))))
    (fun x hx => by
      have hx' : 0 < x := hc.trans (hcd.trans_le (hde.trans hx.1.le))
      exact hpos x hx' (Or.inr (hmon d x (hc.trans hcd) (hde.trans_lt hx.1))))
  have hc' : -J c < -J d :=
    increase_on_interval hcd (f := fun x => -J x) (f' := fun x => -J' x)
      (fun x hx => (hJ x (hc.trans_le hx.1)).neg)
      (fun x hx => neg_pos.mpr (hneg x (hmon c x hc hx.1)
        (hmon x d (hc.trans hx.1) hx.2) (hc.trans hx.1)))
  have hj : 0 < (J b - J a) - (J d - J c) + (J f - J e) := by linarith only [ha', he', hc']
  have hid : (J b - J a) - (J d - J c) + (J f - J e) =
      k * alternating a b c d e f r - M * alternating a b c d e f q - B * alternating a b c d e f p := by
    dsimp [J, alternating]
    ring
  rwa [hid, hpa, hqa, mul_zero, mul_zero, sub_zero, sub_zero] at hj

theorem alternating_convex {a b c d e f p q r : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hde : d ≤ e) (hef : e < f)
    (hpq : p < q) (hr : r < p ∨ q < r)
    (hpa : alternating a b c d e f p = 0) (hqa : alternating a b c d e f q = 0) :
    0 < alternating a b c d e f r := by
  have h : (r-p)/(q-p) < 0 ∨ 1 < (r-p)/(q-p) := by
    rcases hr with h|h
    · exact Or.inl (div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hpq))
    · exact Or.inr ((one_lt_div (sub_pos.mpr hpq)).mpr (by linarith))
  have hcv := strict_rpow_convex h
  have res := alternating_signed (k := 1) ha hab hbc hcd hde hef hpq (by simpa only [one_mul] using hcv) hpa hqa
  simpa only [one_mul] using res

theorem alternating_concave {a b c d e f p q r : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hde : d ≤ e) (hef : e < f)
    (hpr : p < r) (hrq : r < q)
    (hpa : alternating a b c d e f p = 0) (hqa : alternating a b c d e f q = 0) :
    alternating a b c d e f r < 0 := by
  have hpq := hpr.trans hrq
  have hp : 0 < (r-p)/(q-p) := div_pos (sub_pos.mpr hpr) (sub_pos.mpr hpq)
  have hq : (r-p)/(q-p) < 1 := (div_lt_one (sub_pos.mpr hpq)).mpr (by linarith)
  have hcv := (strict_rpow_concave hp hq).neg
  have hcv' : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun x => (-1 : ℝ) * x ^ ((r-p)/(q-p))) := by
    refine ⟨convex_Ioi _, ?_⟩
    intro x hx y hy hxy t s ht hs hts
    simpa only [neg_one_mul, Pi.neg_apply] using (hcv.2 hx hy hxy ht hs hts)
  have res := alternating_signed (k := -1) ha hab hbc hcd hde hef hpq hcv' hpa hqa
  simpa only [neg_one_mul, neg_pos] using res

noncomputable def moment (p a b c x y z : ℝ) : ℝ :=
  (prim p a - prim p x) + (prim p b - prim p y) + (prim p c - prim p z)

/-- The positive oriented interval is to the left of the cutoff and the negative
    oriented interval is to the right. Degenerate intervals are allowed. -/
def separated (s a x : ℝ) : Prop :=
    a = x ∨ (x < a ∧ a ≤ s) ∨ (a < x ∧ s ≤ a)

theorem separated_strict {p q s a b c x y z : ℝ}
    (hpq : p < q) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hax : separated s a x) (hby : separated s b y) (hcz : separated s c z)
    (hne : a ≠ x ∨ b ≠ y ∨ c ≠ z)
    (hp : moment p a b c x y z = 0) : moment q a b c x y z < 0 := by
  let K := s ^ (q-p)
  let J (t : ℝ) := prim q t - K * prim p t
  let J' (t : ℝ) := t^(p-1) * (t^(q-p) - K)
  have hJ (t : ℝ) (ht : 0 < t) : HasDerivAt J (J' t) t := by
    have h := (prim_hasDerivAt (p := q) ht).sub ((prim_hasDerivAt (p := p) ht).const_mul K)
    have he : J' t = t ^ (q-1) - K * t ^ (p-1) := by
      unfold J'
      rw [mul_sub, ← Real.rpow_add ht, show p-1+(q-p)=q-1 by ring]
      ring
    rw [he]
    exact h
  have hlt (t : ℝ) (ht : 0 < t) (hts : t < s) : J' t < 0 :=
    mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht _)
      (sub_neg.mpr (Real.rpow_lt_rpow ht.le hts (sub_pos.mpr hpq)))
  have hgt (t : ℝ) (ht : 0 < t) (hst : s < t) : 0 < J' t :=
    mul_pos (Real.rpow_pos_of_pos ht _) (sub_pos.mpr (Real.rpow_lt_rpow hs.le hst (sub_pos.mpr hpq)))
  have hleg {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (h : separated s l r) :
      J l ≤ J r ∧ (l ≠ r → J l < J r) := by
    rcases h with h | ⟨hrl, hls⟩ | ⟨hlr, hsl⟩
    · subst r
      exact ⟨le_refl _, fun hn => (hn rfl).elim⟩
    · have hw : -J r < -J l :=
        increase_on_interval hrl (f := fun t => -J t) (f' := fun t => -J' t)
            (fun t ht => (hJ t (hr.trans_le ht.1)).neg)
            (fun t ht => neg_pos.mpr (hlt t (hr.trans ht.1) (ht.2.trans_le hls)))
      have hw' : J l < J r := by linarith only [hw]
      exact ⟨hw'.le, fun _ => hw'⟩
    · have hw : J l < J r := increase_on_interval hlr
        (fun t ht => hJ t (hl.trans_le ht.1))
        (fun t ht => hgt t (hl.trans ht.1) (hsl.trans_lt ht.1))
      exact ⟨hw.le, fun _ => hw⟩
  obtain ⟨h₁, h₁'⟩ := hleg ha hx hax
  obtain ⟨h₂, h₂'⟩ := hleg hb hy hby
  obtain ⟨h₃, h₃'⟩ := hleg hc hz hcz
  have hsum : (J a - J x) + (J b - J y) + (J c - J z) < 0 := by
    rcases hne with h|h|h
    · linarith only [h₁' h, h₂, h₃]
    · linarith only [h₁, h₂' h, h₃]
    · linarith only [h₁, h₂, h₃' h]
  have hei : (J a - J x) + (J b - J y) + (J c - J z) =
      moment q a b c x y z - K * moment p a b c x y z := by
    dsimp [J, moment]
    ring
  rwa [hei, hp, mul_zero, sub_zero] at hsum

lemma moment_swap (p a b c x y z : ℝ) : moment p x y z a b c = -moment p a b c x y z := by
  unfold moment
  ring

lemma alternating_link (p a b c d e f : ℝ) :
    moment p b c f a d e = alternating a b c d e f p := by
  unfold moment alternating
  ring

/-- The middle ranked pair can be the sole reversal only in the alternating cases. -/
theorem separated_or_alternating {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (_hz : 0 < z)
    (hab : a ≤ b) (hbc : b ≤ c) (hxy : x ≤ y) (hyz : y ≤ z) :
    (∃ s, 0 < s ∧ separated s a x ∧ separated s b y ∧ separated s c z) ∨
    (∃ s, 0 < s ∧ separated s x a ∧ separated s y b ∧ separated s z c) ∨
    (x < a ∧ b < y ∧ z < c) ∨ (a < x ∧ y < b ∧ c < z) := by
  rcases lt_trichotomy a x with h₁ | h₁ | h₁ <;>
    rcases lt_trichotomy b y with h₂ | h₂ | h₂ <;>
      rcases lt_trichotomy c z with h₃ | h₃ | h₃
  · exact Or.inl ⟨a, ha, Or.inr (Or.inr ⟨h₁, le_rfl⟩), Or.inr (Or.inr ⟨h₂, hab⟩), Or.inr (Or.inr ⟨h₃, (hab.trans hbc)⟩)⟩
  · exact Or.inl ⟨a, ha, Or.inr (Or.inr ⟨h₁, le_rfl⟩), Or.inr (Or.inr ⟨h₂, hab⟩), Or.inl h₃⟩
  · exact Or.inr (Or.inl ⟨y, hy, Or.inr (Or.inl ⟨h₁, hxy⟩), Or.inr (Or.inl ⟨h₂, le_rfl⟩), Or.inr (Or.inr ⟨h₃, hyz⟩)⟩)
  · exact Or.inl ⟨a, ha, Or.inr (Or.inr ⟨h₁, le_rfl⟩), Or.inl h₂, Or.inr (Or.inr ⟨h₃, (hab.trans hbc)⟩)⟩
  · exact Or.inl ⟨a, ha, Or.inr (Or.inr ⟨h₁, le_rfl⟩), Or.inl h₂, Or.inl h₃⟩
  · exact Or.inr (Or.inl ⟨x, hx, Or.inr (Or.inl ⟨h₁, le_rfl⟩), Or.inl (h₂.symm), Or.inr (Or.inr ⟨h₃, (hxy.trans hyz)⟩)⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂, h₃⟩))
  · exact Or.inr (Or.inl ⟨x, hx, Or.inr (Or.inl ⟨h₁, le_rfl⟩), Or.inr (Or.inr ⟨h₂, hxy⟩), Or.inl (h₃.symm)⟩)
  · exact Or.inr (Or.inl ⟨x, hx, Or.inr (Or.inl ⟨h₁, le_rfl⟩), Or.inr (Or.inr ⟨h₂, hxy⟩), Or.inr (Or.inr ⟨h₃, (hxy.trans hyz)⟩)⟩)
  · exact Or.inl ⟨a, ha, Or.inl h₁, Or.inr (Or.inr ⟨h₂, hab⟩), Or.inr (Or.inr ⟨h₃, (hab.trans hbc)⟩)⟩
  · exact Or.inl ⟨a, ha, Or.inl h₁, Or.inr (Or.inr ⟨h₂, hab⟩), Or.inl h₃⟩
  · exact Or.inr (Or.inl ⟨y, hy, Or.inl (h₁.symm), Or.inr (Or.inl ⟨h₂, le_rfl⟩), Or.inr (Or.inr ⟨h₃, hyz⟩)⟩)
  · exact Or.inl ⟨a, ha, Or.inl h₁, Or.inl h₂, Or.inr (Or.inr ⟨h₃, (hab.trans hbc)⟩)⟩
  · exact Or.inl ⟨a, ha, Or.inl h₁, Or.inl h₂, Or.inl h₃⟩
  · exact Or.inl ⟨c, hc, Or.inl h₁, Or.inl h₂, Or.inr (Or.inl ⟨h₃, le_rfl⟩)⟩
  · exact Or.inl ⟨b, hb, Or.inl h₁, Or.inr (Or.inl ⟨h₂, le_rfl⟩), Or.inr (Or.inr ⟨h₃, hbc⟩)⟩
  · exact Or.inl ⟨b, hb, Or.inl h₁, Or.inr (Or.inl ⟨h₂, le_rfl⟩), Or.inl h₃⟩
  · exact Or.inl ⟨c, hc, Or.inl h₁, Or.inr (Or.inl ⟨h₂, hbc⟩), Or.inr (Or.inl ⟨h₃, le_rfl⟩)⟩
  · exact Or.inl ⟨a, ha, Or.inr (Or.inl ⟨h₁, le_rfl⟩), Or.inr (Or.inr ⟨h₂, hab⟩), Or.inr (Or.inr ⟨h₃, (hab.trans hbc)⟩)⟩
  · exact Or.inl ⟨a, ha, Or.inr (Or.inl ⟨h₁, le_rfl⟩), Or.inr (Or.inr ⟨h₂, hab⟩), Or.inl h₃⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h₁, h₂, h₃⟩))
  · exact Or.inl ⟨a, ha, Or.inr (Or.inl ⟨h₁, le_rfl⟩), Or.inl h₂, Or.inr (Or.inr ⟨h₃, (hab.trans hbc)⟩)⟩
  · exact Or.inl ⟨a, ha, Or.inr (Or.inl ⟨h₁, le_rfl⟩), Or.inl h₂, Or.inl h₃⟩
  · exact Or.inl ⟨c, hc, Or.inr (Or.inl ⟨h₁, (hab.trans hbc)⟩), Or.inl h₂, Or.inr (Or.inl ⟨h₃, le_rfl⟩)⟩
  · exact Or.inl ⟨b, hb, Or.inr (Or.inl ⟨h₁, hab⟩), Or.inr (Or.inl ⟨h₂, le_rfl⟩), Or.inr (Or.inr ⟨h₃, hbc⟩)⟩
  · exact Or.inl ⟨b, hb, Or.inr (Or.inl ⟨h₁, hab⟩), Or.inr (Or.inl ⟨h₂, le_rfl⟩), Or.inl h₃⟩
  · exact Or.inl ⟨c, hc, Or.inr (Or.inl ⟨h₁, (hab.trans hbc)⟩), Or.inr (Or.inl ⟨h₂, hbc⟩), Or.inr (Or.inl ⟨h₃, le_rfl⟩)⟩

/-- For two distinct sorted positive triples, two normalized power-sum coincidences
    force alternating orientation, and determine the sign at every other real exponent.
    The normalized value at exponent 0 is the log of the quotient of products. -/
theorem moment_global_sign {p q a b c x y z : ℝ}
    (hpq : p < q)
    (ha : 0 < a) (hx : 0 < x)
    (hab : a ≤ b) (hbc : b ≤ c) (hxy : x ≤ y) (hyz : y ≤ z)
    (hne : a ≠ x ∨ b ≠ y ∨ c ≠ z)
    (hp : moment p a b c x y z = 0) (hq : moment q a b c x y z = 0) :
    ∃ k : ℝ, (k = 1 ∨ k = -1) ∧
      (∀ r, r < p ∨ q < r → 0 < k * moment r a b c x y z) ∧
      (∀ r, p < r → r < q → k * moment r a b c x y z < 0) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have hy := hx.trans_le hxy
  have hz := hy.trans_le hyz
  rcases separated_or_alternating ha hb hc hx hy hz hab hbc hxy hyz with hl|hr|hp'|hn'
  · obtain ⟨s, hs, hax, hby, hcz⟩ := hl
    have hh := separated_strict hpq hs ha hb hc hx hy hz hax hby hcz hne hp
    linarith only [hh, hq]
  · obtain ⟨s, hs, hxa, hyb, hzc⟩ := hr
    have hne' : x ≠ a ∨ y ≠ b ∨ z ≠ c := by
      rcases hne with h|h|h
      · exact Or.inl (Ne.symm h)
      · exact Or.inr (Or.inl (Ne.symm h))
      · exact Or.inr (Or.inr (Ne.symm h))
    have hp₁ : moment p x y z a b c = 0 := by rw [moment_swap, hp, neg_zero]
    have hh := separated_strict hpq hs hx hy hz ha hb hc hxa hyb hzc hne' hp₁
    rw [moment_swap, hq, neg_zero] at hh
    exact False.elim ((lt_irrefl 0) hh)
  · obtain ⟨hxa, hby, hzc⟩ := hp'
    have hp' : alternating x a b y z c p = 0 := by rwa [← alternating_link]
    have hq' : alternating x a b y z c q = 0 := by rwa [← alternating_link]
    refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · intro r hr
      rw [one_mul, alternating_link]
      exact alternating_convex hx hxa hab hby hyz hzc hpq hr hp' hq'
    · intro r hpr hrq
      rw [one_mul, alternating_link]
      exact alternating_concave hx hxa hab hby hyz hzc hpr hrq hp' hq'
  · obtain ⟨hax, hyb, hcz⟩ := hn'
    have hp' : alternating a x y b c z p = 0 := by rw [← alternating_link, moment_swap, hp, neg_zero]
    have hq' : alternating a x y b c z q = 0 := by rw [← alternating_link, moment_swap, hq, neg_zero]
    refine ⟨-1, Or.inr rfl, ?_, ?_⟩
    · intro r hr
      rw [neg_one_mul, ← moment_swap, alternating_link]
      exact alternating_convex ha hax hxy hyb hbc hcz hpq hr hp' hq'
    · intro r hpr hrq
      rw [neg_one_mul, ← moment_swap, alternating_link]
      exact alternating_concave ha hax hxy hyb hbc hcz hpr hrq hp' hq'

theorem three_normalized_moments_unique {p q r a b c x y z : ℝ}
    (hpq : p < q) (hqr : q < r) (ha : 0 < a) (hx : 0 < x)
    (hab : a ≤ b) (hbc : b ≤ c) (hxy : x ≤ y) (hyz : y ≤ z)
    (hp : moment p a b c x y z = 0) (hq : moment q a b c x y z = 0)
    (hr : moment r a b c x y z = 0) : a = x ∧ b = y ∧ c = z := by
  by_contra hn
  push Not at hn
  have hn' : a ≠ x ∨ b ≠ y ∨ c ≠ z := by tauto
  obtain ⟨k, _, ho, _⟩ := moment_global_sign hpq ha hx hab hbc hxy hyz hn' hp hq
  have hh := ho r (Or.inr hqr)
  rw [hr, mul_zero] at hh
  exact (lt_irrefl 0) hh

lemma moment_of_ne_zero {p : ℝ} (hp : p ≠ 0) (a b c x y z : ℝ) :
    moment p a b c x y z = ((a^p + b^p + c^p) - (x^p + y^p + z^p))/p := by
  simp only [moment, prim, if_neg hp]
  ring

theorem three_exponents_unique {p q r a b c x y z : ℝ}
    (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hr₀ : r ≠ 0)
    (hpq : p < q) (hqr : q < r) (ha : 0 < a) (hx : 0 < x)
    (hab : a ≤ b) (hbc : b ≤ c) (hxy : x ≤ y) (hyz : y ≤ z)
    (hp : a^p + b^p + c^p = x^p + y^p + z^p)
    (hq : a^q + b^q + c^q = x^q + y^q + z^q)
    (hr : a^r + b^r + c^r = x^r + y^r + z^r) : a = x ∧ b = y ∧ c = z := by
  apply three_normalized_moments_unique hpq hqr ha hx hab hbc hxy hyz
  · simp only [moment_of_ne_zero hp₀, hp, sub_self, zero_div]
  · simp only [moment_of_ne_zero hq₀, hq, sub_self, zero_div]
  · simp only [moment_of_ne_zero hr₀, hr, sub_self, zero_div]

theorem integer_example :
    (1 : ℕ)+5+6 = 2+3+7 ∧ (1 : ℕ)^2+5^2+6^2 = 2^2+3^2+7^2 ∧
    (1 : ℕ)^3+5^3+6^3 ≠ 2^3+3^3+7^3 := by decide

/-- Changing the exponent through zero has the normalized log limit. -/
theorem moment_tendsto_zero {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Filter.Tendsto (fun p : ℝ => moment p a b c x y z) (𝓝[≠] 0)
      (𝓝 (moment 0 a b c x y z)) := by
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun p : ℝ => t ^ p) (Real.log t) 0 := by
    simp only [Real.rpow_def_of_pos ht]
    have he := ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log t)).exp
    simpa using he
  have he := (((hd a ha).sub (hd x hx)).add ((hd b hb).sub (hd y hy))).add
    ((hd c hc).sub (hd z hz))
  have hs := he.tendsto_slope
  unfold slope at hs
  simp only [Pi.sub_apply, Pi.add_apply, vsub_eq_sub, sub_zero, Real.rpow_zero, sub_self, add_zero, smul_eq_mul] at hs
  have hev : ∀ᶠ p : ℝ in 𝓝[≠] 0,
      p⁻¹ * ((a^p-x^p)+(b^p-y^p)+(c^p-z^p)) = moment p a b c x y z := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp' : p ≠ 0 := hp
    rw [moment_of_ne_zero hp']
    ring
  have h0 : moment 0 a b c x y z =
      Real.log a - Real.log x + (Real.log b - Real.log y) + (Real.log c - Real.log z) := by
    simp [moment, prim]
  rw [h0]
  exact hs.congr' hev

lemma moment_zero_log {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    moment 0 a b c x y z = Real.log ((a*b*c)/(x*y*z)) := by
  have hab : a*b ≠ 0 := mul_ne_zero ha.ne' hb.ne'
  have hxy : x*y ≠ 0 := mul_ne_zero hx.ne' hy.ne'
  rw [Real.log_div (mul_ne_zero hab hc.ne') (mul_ne_zero hxy hz.ne'),
      Real.log_mul hab hc.ne', Real.log_mul hxy hz.ne', Real.log_mul ha.ne' hb.ne',
      Real.log_mul hx.ne' hy.ne']
  simp [moment, prim]
  ring

theorem exact_sharp_example : moment 1 2 3 7 1 5 6 = 0 ∧ moment 2 2 3 7 1 5 6 = 0 := by
  constructor
  · norm_num [moment, prim, Real.rpow_one]
  · norm_num [moment, prim, Real.rpow_two]

theorem sharp_integer_support (r : ℝ) (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) (hr₂ : r ≠ 2) :
    (2 : ℝ)^r + 3^r + 7^r ≠ (1 : ℝ)^r + 5^r + 6^r := by
  intro h
  have hz : moment r 2 3 7 1 5 6 = 0 := by rw [moment_of_ne_zero hr₀, h, sub_self, zero_div]
  have hp : alternating 1 2 3 5 6 7 1 = 0 := by rw [← alternating_link, exact_sharp_example.1]
  have hq : alternating 1 2 3 5 6 7 2 = 0 := by rw [← alternating_link, exact_sharp_example.2]
  have hr : alternating 1 2 3 5 6 7 r = 0 := by rwa [← alternating_link]
  by_cases hh : r < 1 ∨ 2 < r
  · have hc := alternating_convex (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hh hp hq
    linarith only [hc, hr]
  · have hr' : 1 < r := by
      rcases lt_trichotomy r 1 with hh'|hh'|hh'
      · exact (hh (Or.inl hh')).elim
      · exact (hr₁ hh').elim
      · exact hh'
    have hr'' : r < 2 := by
      rcases lt_trichotomy r 2 with hh'|hh'|hh'
      · exact hh'
      · exact (hr₂ hh').elim
      · exact (hh (Or.inr hh')).elim
    have hc := alternating_concave (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hr' hr'' hp hq
    linarith only [hc, hr]

lemma moment_zero_iff_same_product {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    moment 0 a b c x y z = 0 ↔ a * b * c = x * y * z := by
  have hxyz : 0 < x*y*z := by positivity
  rw [moment_zero_log ha hb hc hx hy hz]
  constructor
  · intro hl
    have he := Real.exp_log (show 0 < (a*b*c)/(x*y*z) by positivity)
    rw [hl, Real.exp_zero] at he
    have hh := (div_eq_iff hxyz.ne').mp he.symm
    simpa using hh
  · intro he
    rw [he, div_self hxyz.ne', Real.log_one]

theorem exact_log_moment_fixture :
    (1 : ℕ)+5+6 = 2+3+7 ∧ (1 : ℕ)^2+5^2+6^2 = 2^2+3^2+7^2 ∧
    (1 : ℕ)^3+5^3+6^3 + 36 = 2^3+3^3+7^3 ∧
    (2 : ℕ)*32*64 = 4*8*128 := by decide

#print axioms prim_hasDerivAt
#print axioms prim_increasing
#print axioms deriv2_rpow
#print axioms strict_rpow_convex
#print axioms strict_rpow_concave
#print axioms convex_left
#print axioms convex_right
#print axioms convex_middle
#print axioms alternating_signed
#print axioms alternating_convex
#print axioms alternating_concave
#print axioms separated_strict
#print axioms moment_swap
#print axioms alternating_link
#print axioms separated_or_alternating
#print axioms moment_global_sign
#print axioms three_normalized_moments_unique
#print axioms moment_of_ne_zero
#print axioms three_exponents_unique
#print axioms moment_tendsto_zero
#print axioms moment_zero_log
#print axioms exact_sharp_example
#print axioms sharp_integer_support
#print axioms integer_example
#print axioms moment_zero_iff_same_product
#print axioms exact_log_moment_fixture
end ThreeMoment
