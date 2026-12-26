import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
