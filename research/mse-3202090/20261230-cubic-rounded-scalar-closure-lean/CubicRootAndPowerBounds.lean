
namespace CubicRootAndPowerBounds
open Lean.Grind Std CubicLogFactorial CubicDiscreteLogBounds
attribute [local instance] Lean.Grind.Semiring.natCast
variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

theorem cube_increasing (x y : E) (hx : 0≤x) (hy : 0<y) (lt : x<y) : x^3<y^3 := by
  have u := OrderedRing.mul_nonneg hx hx
  have v := OrderedRing.mul_nonneg hx (Preorder.le_of_lt hy)
  have w := OrderedRing.mul_pos hy hy
  have pos : 0<y*y+y*x+x*x := by grind only
  have d : 0<y-x := by grind only
  have h := OrderedRing.mul_pos d pos
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  grind only

theorem lt_of_cube_lt (x y : E) (_hx : 0≤x) (hy : 0≤y) (lt : x^3<y^3) : x<y := by
  rcases LinearOrder.trichotomy x y with l|e|g
  · exact l
  · rw [e] at lt
    exact False.elim (Preorder.lt_irrefl _ lt)
  · have p := cube_increasing y x hy (Preorder.lt_of_le_of_lt hy g) g
    exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_trans p lt))

omit [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E] in
theorem cube_pow (t : E) (n : Nat) : (t^3)^n=(t^n)^3 := by
  induction n with
  | zero => simp only [Semiring.pow_zero,Semiring.one_pow]
  | succ n ih =>
    calc
      _ = (t^3)^n*t^3 := Semiring.pow_succ _ _
      _ = (t^n)^3*t^3 := by rw [ih]
      _ = (t^n*t)^3 := (CommSemiring.mul_pow (t^n) t 3).symm
      _ = _ := by rw [Semiring.pow_succ t n]

theorem cubic_p_window (p q t : E) (m : Nat) (tp : 0<t) (qp : 1<q) (pq : q<p)
    (qt : q=t^3) (eqn : p^3-p=q^m-q) : t^m<p ∧ p<t^m+1 := by
  have tPow := pow_pos_explicit t tp m
  have one := OrderedRing.zero_lt_one (R:=E)
  have p1 := Preorder.lt_trans qp pq
  have p0 := Preorder.lt_trans one p1
  have pe : p^3=(t^m)^3+(p-q) := by rw [qt,cube_pow] at eqn; grind only
  have lower : (t^m)^3<p^3 := by grind only
  have hLower := lt_of_cube_lt (t^m) p (Preorder.le_of_lt tPow) (Preorder.le_of_lt p0) lower
  have d1 : 0<p-1 := by grind only
  have d2 : 0<3*p-1 := by grind only
  have pcalc := OrderedRing.mul_pos d1 d2
  have q0 := Preorder.lt_trans one qp
  have upper : (p-1)^3<(t^m)^3 := by
    simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at pe ⊢
    grind only
  have hUpper := lt_of_cube_lt (p-1) (t^m) (Preorder.le_of_lt d1) (Preorder.le_of_lt tPow) upper
  exact ⟨hLower,by grind only⟩

theorem cubic_u_window (t u : E) (tp : 0<t) (up : 0<u) (e : u^3-u=t^3) :
    t<u ∧ u<t+(3*t)⁻¹ := by
  have lower : t^3<u^3 := by grind only
  have lt := lt_of_cube_lt t u (Preorder.le_of_lt tp) (Preorder.le_of_lt up) lower
  have d : 0<u-t := by grind only
  have h := OrderedRing.mul_pos d (OrderedRing.mul_pos d d)
  have three : (0:E)<3 := by have o := OrderedRing.zero_lt_one (R:=E); grind only
  have pos := OrderedRing.mul_pos three tp
  have ht : (u-t)*(3*t)<1 := by
    simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at e
    have c : (u-t)*(3*t)*u<u := by grind only
    exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right up).mp
      (by simpa only [Semiring.one_mul] using c)
  have hh := (Field.IsOrdered.lt_mul_inv_iff_mul_lt (u-t) 1 pos).mpr ht
  rw [Semiring.one_mul] at hh
  exact ⟨lt,by grind only⟩

theorem root_modulus_window (t u v : E) (t1 : 1<t) (tu : t<u) (v0 : 0≤v)
    (hv : v=u∨v*v=u*u-1) : t-t⁻¹<v ∧ v≤u := by
  have one := OrderedRing.zero_lt_one (R:=E)
  have tp := Preorder.lt_trans one t1
  have up := Preorder.lt_trans tp tu
  have inv := Field.mul_inv_cancel (Preorder.ne_of_gt tp)
  have it := Field.IsOrdered.inv_pos_iff.mpr tp
  have tt := OrderedRing.mul_lt_mul_of_pos_right t1 tp
  have small : t⁻¹<1 := by
    have c := (Field.IsOrdered.mul_inv_lt_iff_lt_mul 1 1 tp).mpr
      (by simpa only [Semiring.one_mul] using t1)
    simpa only [Semiring.one_mul] using c
  have tsub : 0<t-t⁻¹ := by grind only
  have u2 : t*t<u*u := by
    have a := OrderedRing.mul_lt_mul_of_pos_left tu tp
    have b := OrderedRing.mul_lt_mul_of_pos_right tu up
    exact Preorder.lt_trans a b
  rcases hv with rfl|eq
  · exact ⟨by grind only,IsPreorder.le_refl _⟩
  · have cut : (t-t⁻¹)*(t-t⁻¹)<v*v := by
      have v := OrderedRing.mul_lt_mul_of_pos_right small it
      grind only
    have lo : t-t⁻¹<v := by
      by_cases hv : t-t⁻¹<v
      · exact hv
      · have h : v≤t-t⁻¹ := by grind only
        have a := OrderedRing.mul_le_mul_of_nonneg_right h v0
        have b := OrderedRing.mul_le_mul_of_nonneg_left h (Preorder.le_of_lt tsub)
        exact False.elim (Preorder.lt_irrefl _ (Preorder.lt_of_lt_of_le cut (IsPreorder.le_trans _ _ _ a b)))
    have hi : v≤u := by
      by_cases hv : v≤u
      · exact hv
      · have h : u<v := by grind only
        have a := OrderedRing.mul_lt_mul_of_pos_left h up
        have b := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt h) v0
        have c := Preorder.lt_of_lt_of_le a b
        grind only
    exact ⟨lo,hi⟩

/-- The real correction is especially small because p is the first integer
    above the real cubic-root scale t^m, not a coarse multiple of it. -/
theorem real_correction_bound (log : E→E) (h : LogLaws log) (p q t : E) (m : Nat)
    (_t1 : 1<t) (_pt : t^m<p) (pt' : p<t^m+1) (tpow : 1<t^m)
    (tlarge : (2:E)<t*t^m) (qp : 0<q) (pq : q<p) (eqn : p^3-p=(t^m)^3-q) :
    0≤log (p^3*((t^m)^3)⁻¹) ∧ log (p^3*((t^m)^3)⁻¹)<t*(t^m)⁻¹ := by
  let P := t^m
  have one := OrderedRing.zero_lt_one (R:=E)
  have P0 : 0<P := Preorder.lt_trans one tpow
  have P3 := pow_pos_explicit P P0 3
  have i := Field.mul_inv_cancel (Preorder.ne_of_gt P3)
  have ip := Field.mul_inv_cancel (Preorder.ne_of_gt P0)
  have zpos := Field.IsOrdered.inv_pos_iff.mpr P3
  have an : 0<(p-q)*((P^3)⁻¹) := OrderedRing.mul_pos (by grind only) zpos
  have rel : p^3*((P^3)⁻¹)=1+(p-q)*((P^3)⁻¹) := by
    have e : p^3=P^3+(p-q) := by change p^3-p=P^3-q at eqn; grind only
    rw [e,Semiring.right_distrib,i]
  have low : (1:E)<p^3*((P^3)⁻¹) := by rw [rel]; grind only
  have a := h.monotone _ _ one (Preorder.le_of_lt low)
  rw [h.one] at a
  have b := h.sub_one_upper _ (Preorder.lt_trans one low)
  rw [rel] at b
  have pB : p-q<2*P := by
    change p<P+1 at pt'
    change 1<P at tpow
    grind only
  have cc := OrderedRing.mul_lt_mul_of_pos_right pB zpos
  have d : 2*P*((P^3)⁻¹)<t*P⁻¹ := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right P3).mp
    have ll : 2*P*((P^3)⁻¹)*(P^3)=2*P := by
      rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt P3),Semiring.mul_one]
    have jl : t*P⁻¹*(P^3)=(t*P)*P := by
      simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
      grind only
    rw [ll,jl]
    exact OrderedRing.mul_lt_mul_of_pos_right tlarge P0
  have b' : log (1+(p-q)*((P^3)⁻¹))≤(p-q)*((P^3)⁻¹) := by grind only
  rw [←rel] at b'
  exact ⟨a,Preorder.lt_trans (Preorder.lt_of_le_of_lt b' cc) d⟩

#print axioms cube_increasing
#print axioms lt_of_cube_lt
#print axioms cube_pow
#print axioms cubic_p_window
#print axioms cubic_u_window
#print axioms root_modulus_window
#print axioms real_correction_bound
end CubicRootAndPowerBounds
