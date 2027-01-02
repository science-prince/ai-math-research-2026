
import Init

namespace CubicOrderedAlgebra

set_option linter.unusedSectionVars false

open Lean.Grind Std

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

theorem power_positive (a : F) (h : 0<a) (n : Nat) : 0<a^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h

theorem powers_strict_inc (a : F) (ha : 1<a) (i j : Nat) (h : i<j) :
    a^i<a^j := by
  have z : 0<a := Preorder.lt_trans OrderedRing.zero_lt_one ha
  have step (n : Nat) : a^n<a^(n+1) := by
    have e := OrderedRing.mul_lt_mul_of_pos_left ha (power_positive a z n)
    simpa only [Semiring.mul_one,←Semiring.pow_succ] using e
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · simpa [e] using step j
    · exact Preorder.lt_trans (ih (by omega)) (step j)

theorem powers_strict_dec (a : F) (h0 : 0<a) (ha : a<1) (i j : Nat) (h : i<j) :
    a^j<a^i := by
  have step (n : Nat) : a^(n+1)<a^n := by
    have e := OrderedRing.mul_lt_mul_of_pos_left ha (power_positive a h0 n)
    simpa only [Semiring.mul_one,←Semiring.pow_succ] using e
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · simpa [e] using step j
    · exact Preorder.lt_trans (step j) (ih (by omega))

theorem positive_powers_injective (a : F) (h0 : 0<a) (hn : a≠1) :
    Function.Injective (fun n : Nat => a^n) := by
  intro i j e
  have es : a^i=a^j := e
  rcases Nat.lt_trichotomy i j with hi|hij|hj
  · rcases LinearOrder.trichotomy a 1 with h|h|h
    · exact False.elim (Preorder.ne_of_lt (powers_strict_dec a h0 h i j hi) es.symm)
    · exact False.elim (hn h)
    · exact False.elim (Preorder.ne_of_lt (powers_strict_inc a h i j hi) es)
  · exact hij
  · rcases LinearOrder.trichotomy a 1 with h|h|h
    · exact False.elim (Preorder.ne_of_lt (powers_strict_dec a h0 h j i hj) es)
    · exact False.elim (hn h)
    · exact False.elim (Preorder.ne_of_lt (powers_strict_inc a h j i hj) es.symm)

/-- The actual real alpha2 ratio, expressed without division. -/
theorem cubic_ratio_positive_ne_one (u s a : F) (hu : 1<u) (hs : s=1 ∨ s= -1)
    (h : a*(u*(u-s))=(u+s)*(u+s)) : 0<a ∧ a≠1 := by
  have h01 : (0:F)<1 := OrderedRing.zero_lt_one
  have u0 : 0<u := Preorder.lt_trans h01 hu
  have p1 : 0<u-s := by rcases hs with z|z <;> rw [z] <;> grind only
  have p2 : 0<u+s := by rcases hs with z|z <;> rw [z] <;> grind only
  have B0 := OrderedRing.mul_pos u0 p1
  have e : 0*(u*(u-s))<a*(u*(u-s)) := by
    rw [Semiring.zero_mul,h]
    exact OrderedRing.mul_pos p2 p2
  refine ⟨(Field.IsOrdered.mul_lt_mul_iff_of_pos_right B0).mp e,?_⟩
  intro hA
  rw [hA,Semiring.one_mul] at h
  rcases hs with z|z
  · rw [z] at h
    have k : 3*u+1=0 := by grind only
    grind only
  · rw [z] at h
    have k : 1-3*u=0 := by grind only
    grind only

theorem cubic_ratio_powers_injective (u s a : F) (hu : 1<u) (hs : s=1 ∨ s= -1)
    (h : a*(u*(u-s))=(u+s)*(u+s)) :
    Function.Injective (fun n : Nat => a^n) := by
  obtain ⟨ap,an⟩ := cubic_ratio_positive_ne_one u s a hu hs h
  exact positive_powers_injective a ap an

theorem positive_cubes_strict (a b : F) (ha : 0<a) (h : a<b) :
    a*a*a<b*b*b := by
  have bp := Preorder.lt_trans ha h
  have h1 := OrderedRing.mul_lt_mul_of_pos_right h ha
  have h2 := OrderedRing.mul_lt_mul_of_pos_left h bp
  have h3 := OrderedRing.mul_lt_mul_of_pos_right (Preorder.lt_trans h1 h2) ha
  have h4 := OrderedRing.mul_lt_mul_of_pos_left h (OrderedRing.mul_pos bp bp)
  exact Preorder.lt_trans h3 h4

theorem positive_cubes_reflect (a b : F) (_ha : 0<a) (hb : 0<b) (h : a*a*a<b*b*b) :
    a<b := by
  rcases LinearOrder.trichotomy a b with z|z|z
  · exact z
  · rw [z] at h
    exact False.elim (Preorder.lt_irrefl _ h)
  · exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_trans h (positive_cubes_strict b a hb z)))

theorem real_cubic_root_bracket (u t : F) (hu : 0<u) (ht : 0<t) (h : u*u*u-u=t*t*t) :
    t<u ∧ 3*t*(u-t)<1 := by
  have hcu : t*t*t<u*u*u := by grind only
  have htu := positive_cubes_reflect t u ht hu hcu
  have d0 : 0<u-t := by grind only
  have d3 := OrderedRing.mul_pos (OrderedRing.mul_pos d0 d0) d0
  have ex : u=(3*t*(u-t))*u+(u-t)*(u-t)*(u-t) := by grind only
  have hlast : (3*t*(u-t))*u<1*u := by rw [Semiring.one_mul]; grind only
  exact ⟨htu,(Field.IsOrdered.mul_lt_mul_iff_of_pos_right hu).mp hlast⟩

theorem upper_and_lower_cube_neighbor (p q w : F) (hp : q<p) (hq : 1<q) (hw : 0<w)
    (h : p*p*p-p=w*w*w-q) :
    w<p ∧ p<w+1 := by
  have z1 : (0:F)<1 := OrderedRing.zero_lt_one
  have p1 := Preorder.lt_trans hq hp
  have p0 := Preorder.lt_trans z1 p1
  have e1 : w*w*w<p*p*p := by grind only
  have low := positive_cubes_reflect w p hw p0 e1
  have pd : 0<p-1 := by grind only
  have p3 : 0<3*p-1 := by grind only
  have pq := OrderedRing.mul_pos pd p3
  have q0 := Preorder.lt_trans z1 hq
  have fact : w*w*w-(p-1)*(p-1)*(p-1)=(p-1)*(3*p-1)+q := by grind only
  have e2 : (p-1)*(p-1)*(p-1)<w*w*w := by grind only
  have away := positive_cubes_reflect (p-1) w pd hw e2
  exact ⟨low,by grind only⟩

theorem cube_neighbor_error (p q w : F) (h : p*p*p-p=w*w*w-q)
    (hp : q<p) (hq : 2<q) (hw : 0<w) :
    0<p*p*p-w*w*w ∧ p*p*p-w*w*w<2*w := by
  have h1 : 1<q := by grind only
  have pp := (upper_and_lower_cube_neighbor p q w hp h1 hw h).2
  have w1 : 1<w := by grind only
  exact ⟨by grind only,by grind only⟩

theorem positive_squares_reflect (a b : F) (ha : 0<a) (hb : 0<b) (h : a*a<b*b) : a<b := by
  rcases LinearOrder.trichotomy a b with z|z|z
  · exact z
  · rw [z] at h
    exact False.elim (Preorder.lt_irrefl _ h)
  · have e1 := OrderedRing.mul_lt_mul_of_pos_left z hb
    have e2 := OrderedRing.mul_lt_mul_of_pos_right z ha
    exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_trans h (Preorder.lt_trans e1 e2)))

theorem nonreal_root_modulus_lower (t u v : F) (ht : 1<t) (htu : t<u) (hv : 0<v)
    (h : v*v=u*u-1) : t-t⁻¹<v := by
  have t0 : 0<t := Preorder.lt_trans OrderedRing.zero_lt_one ht
  have u0 : 0<u := Preorder.lt_trans t0 htu
  have tsq := Preorder.lt_trans (OrderedRing.mul_lt_mul_of_pos_right htu t0)
    (OrderedRing.mul_lt_mul_of_pos_left htu u0)
  have t2 : 1<t*t := by
    have z := OrderedRing.mul_lt_mul_of_pos_left ht t0
    rw [Semiring.mul_one] at z
    exact Preorder.lt_trans ht z
  have tz : 0<t*t-1 := by grind only
  have tzv := OrderedRing.mul_pos t0 hv
  have tp := OrderedRing.mul_pos t0 t0
  have hsq : (t*t-1)*(t*t-1)<(t*v)*(t*v) := by
    calc
      _ < (t*t)*(t*t-1) := OrderedRing.mul_lt_mul_of_pos_right (by grind only) tz
      _ < (t*t)*(u*u-1) := OrderedRing.mul_lt_mul_of_pos_left (by grind only) tp
      _ = _ := by rw [←h]; grind only
  have cmp := positive_squares_reflect (t*t-1) (t*v) tz tzv hsq
  have nt : t≠0 := Preorder.ne_of_gt t0
  have div := Field.inv_mul_cancel nt
  have e : (t-t⁻¹)*t=t*t-1 := by grind only
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right t0).mp
  rw [e,CommRing.mul_comm v t]
  exact cmp

#print axioms power_positive
#print axioms powers_strict_inc
#print axioms powers_strict_dec
#print axioms positive_powers_injective
#print axioms cubic_ratio_positive_ne_one
#print axioms cubic_ratio_powers_injective
#print axioms positive_cubes_reflect
#print axioms real_cubic_root_bracket
#print axioms upper_and_lower_cube_neighbor
#print axioms cube_neighbor_error
#print axioms nonreal_root_modulus_lower

/-- Multiplicative form of the 1.000002 reciprocal-root constant. -/
theorem radius_reciprocal_window (t v : F) (ht : (1000:F)≤t)
    (h : t*t-1<t*v) : (1000000:F)*t<(1000002:F)*v := by
  have z := OrderedRing.zero_lt_one (R:=F)
  have t0 : 0<t := by grind only
  have hz : 0<(1000:F) := by grind only
  have sq : (1000000:F)≤t*t := by
    have f := OrderedRing.mul_le_mul_of_nonneg_left ht (Preorder.le_of_lt hz)
    have g := OrderedRing.mul_le_mul_of_nonneg_right ht (Preorder.le_of_lt t0)
    have e : (1000:F)*1000=1000000 := by grind only
    rw [e] at f
    exact IsPreorder.le_trans _ _ _ f g
  have pos : 0<(1000002:F) := by grind only
  have p := OrderedRing.mul_lt_mul_of_pos_left h pos
  have low : (1000000:F)*(t*t)<(1000002:F)*(t*t-1) := by
    have e : (1000002:F)*(t*t-1)-(1000000:F)*(t*t)=2*(t*t)-1000002 := by grind only
    have f : 0<2*(t*t)-(1000002:F) := by grind only
    grind only
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right t0).mp
  calc
    _ = (1000000:F)*(t*t) := by grind only
    _ < (1000002:F)*(t*t-1) := low
    _ < (1000002:F)*(t*v) := p
    _ = _ := by grind only

theorem nonreal_root_modulus_upper (u v : F) (hu : 0<u) (hv : 0<v)
    (h : v*v=u*u-1) : v<u := by
  apply positive_squares_reflect v u hv hu
  rw [h]
  have z := OrderedRing.zero_lt_one (R:=F)
  grind only

/-- The real denominator estimate 3u/(p-u) < 4t/W, in a strict
    cross-multiplied form. The concrete domain has W=t^m > 1000t. -/
theorem upper_residual_cross (t u p W : F) (ht : 0<t) (_hu : 0<u)
    (ub : 100*u<101*t) (hW : 1000*t<W) (hp : W<p) :
    0<p-u ∧ 3*u*W<4*t*(p-u) := by
  have z := OrderedRing.zero_lt_one (R:=F)
  have tBig : t<W := by grind only
  have W0 : 0<W := Preorder.lt_trans ht tBig
  have uW : 100*u < W := by grind only
  have up : 0<p-u := by grind only
  have g1 := OrderedRing.mul_lt_mul_of_pos_right ub W0
  have g2 := OrderedRing.mul_lt_mul_of_pos_left uW ht
  have g3 := OrderedRing.mul_lt_mul_of_pos_left hp ht
  have ge : 0<t*W := OrderedRing.mul_pos ht W0
  exact ⟨up,by grind only⟩

#print axioms radius_reciprocal_window
#print axioms nonreal_root_modulus_upper
#print axioms upper_residual_cross

end CubicOrderedAlgebra
