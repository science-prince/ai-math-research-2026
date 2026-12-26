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
