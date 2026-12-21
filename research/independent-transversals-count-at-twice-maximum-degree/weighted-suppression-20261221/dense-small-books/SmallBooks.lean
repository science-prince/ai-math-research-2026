import Std

namespace SmallBooks

private theorem max_eq_left {x y : Rat} (h : y ≤ x) : max x y = x := by
  rw [Rat.max_def]
  split <;> grind
private theorem max_eq_right {x y : Rat} (h : x ≤ y) : max x y = y := by
  rw [Rat.max_def, if_pos h]
private theorem min_eq_left {x y : Rat} (h : x ≤ y) : min x y = x := by
  rw [Rat.min_def, if_pos h]
private theorem min_eq_right {x y : Rat} (h : y ≤ x) : min x y = y := by
  rw [Rat.min_def]
  split <;> grind

theorem pole_small (r q a0 A : Rat) (hr : 0 ≤ r)
    (hq : 0 ≤ q) (hra : r ≤ a0) (hA : r+q ≤ A) (h : A+a0 ≤ 1) :
    (2-r)*(2-a0-A) ≤ (2-a0)*(1-r)*(2-q) := by
  have h1 : 0 ≤ (2-r)*(A-r-q) := Rat.mul_nonneg (by grind) (by grind)
  have h2 : 0 ≤ (a0-r)*(r+q) := Rat.mul_nonneg (by grind) (by grind)
  have h3 : 0 ≤ (2-a0)*(r*q) :=
    Rat.mul_nonneg (by grind) (Rat.mul_nonneg hr hq)
  grind

theorem marked_other_pole (G L : Rat) (hG : G ≤ 1) (hL : 0 ≤ L) :
    1+G-2*L ≤ (1+G)*(1-L) := by
  have h := Rat.mul_nonneg (show 0 ≤ 1-G by grind) hL
  grind

theorem marked_page_pole (A a0 : Rat) (hA : 0 ≤ A) (h : A+a0 ≤ 1) :
    2*(1+a0) ≤ (1+A+a0)*(2-A) := by
  have h' := Rat.mul_nonneg hA (show 0 ≤ 1-A-a0 by grind)
  grind

theorem merge_debits (a b c d : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : a*b+c*d ≤ (a+c)*(b+d) := by
  have h1 := Rat.mul_nonneg ha hd
  have h2 := Rat.mul_nonneg hc hb
  grind

private theorem sq_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have h'' := Rat.mul_nonneg h' h'
    grind

theorem two_capped_debits (a b c d p : Rat) (h : a+c ≤ p) :
    a*b+c*d ≤ ((a+b)*(a+b)+(c+d)*(c+d))/4-
      (max 0 (a+b+c+d-2*p))*(max 0 (a+b+c+d-2*p))/8 := by
  by_cases hS : a+b+c+d ≤ 2*p
  · have h1 : max 0 (a+b+c+d-2*p) = 0 := max_eq_left (by grind)
    rw [h1]
    have S1 := sq_nonneg (a-b)
    have S2 := sq_nonneg (c-d)
    grind
  · have h1 : max 0 (a+b+c+d-2*p) = a+b+c+d-2*p := max_eq_right (by grind)
    rw [h1]
    have S1 := sq_nonneg (a-b-c+d)
    have S2 : 0 ≤ (2*p-2*a-2*c)*(b+d-a-c+(a+b+c+d-2*p)) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

def capScore (x S p : Rat) : Rat :=
 (x*x+(S-x)*(S-x))/4 - (max 0 (S-2*p))*(max 0 (S-2*p))/8

theorem capScore_mono (x S T p : Rat) (hx : x ≤ S) (hST : S ≤ T)
    (hxp : x ≤ 2*p) : capScore x S p ≤ capScore x T p := by
  unfold capScore
  by_cases hT : T ≤ 2*p
  · rw [max_eq_left (show S-2*p ≤ 0 by grind),
        max_eq_left (show T-2*p ≤ 0 by grind)]
    have H : 0 ≤ (T-S)*(T+S-2*x) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  · rw [max_eq_right (show 0 ≤ T-2*p by grind)]
    by_cases hS : S ≤ 2*p
    · rw [max_eq_left (show S-2*p ≤ 0 by grind)]
      have H1 : 0 ≤ (2*p-S)*(2*p+S-2*x) :=
        Rat.mul_nonneg (by grind) (by grind)
      have H2 : 0 ≤ (T-2*p)*(T-4*x+6*p) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind
    · rw [max_eq_right (show 0 ≤ S-2*p by grind)]
      have H : 0 ≤ (T-S)*(T+S-4*x+4*p) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind

theorem width_small (u : Rat) (hu : u ≤ 2) (h : 10*u/9 < 1+u*u/4) :
    u < 13/10 := by
  by_cases H : u < 13/10
  · exact H
  · have K : 0 ≤ (u-13/10)*(10/9-(u+13/10)/4) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

theorem maximum_page_positive (u x : Rat) (hu : 1 ≤ u)
    (h : 10*u/9 < x*(u+2)/4) : 40/27 < x := by
  by_cases H : 40/27 < x
  · exact H
  · have K : 0 ≤ (40/27-x)*(u+2) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

theorem capScore_fine (u v x : Rat) (hu : 1 ≤ u) (hu' : u ≤ 13/10)
    (hv : 0 ≤ v) (hv' : 2*v ≤ 2-u) (hx : x ≤ 19/10)
    (hx' : u+2-x ≤ 19/10) :
    capScore x (u+2) (u+v) ≤ (u+v)*(2-v)-8*u/9 := by
  unfold capScore
  rw [max_eq_right (show 0 ≤ u+2-2*(u+v) by grind)]
  have A : 0 ≤ (19/10-x)*(19/10-(u+2-x)) :=
    Rat.mul_nonneg (by grind) (by grind)
  have B : 0 ≤ (u-1)*(101/180-(u+1)/8) :=
    Rat.mul_nonneg (by grind) (by grind)
  have C : 0 ≤ v*(2-u-v) := Rat.mul_nonneg hv (by grind)
  grind

theorem doubling_bonus (p q u : Rat) (hu : 1 ≤ u) (h : p+q ≤ 33/10)
    (h0 : 0 ≤ p+q) :
    16*u/9 ≤ 3*u-(1/10)*(4*p*q) := by
  have S := sq_nonneg (p-q)
  have A : 0 ≤ (33/10-p-q)*(33/10+p+q) :=
    Rat.mul_nonneg (by grind) (by grind)
  grind

theorem diamond_ordered (p q u τ σ : Rat) (hU : u = p+q-2) (hu : 1 ≤ u)
    (hp : u ≤ p) (htp : τ ≤ p) (hsq : σ ≤ q)
    (h : τ+σ ≥ u) (hst : τ ≤ σ) :
    (3/4)*u ≤ q*τ+p*σ-τ-τ*σ := by
  have hQ : q = u+2-p := by grind
  subst q
  have K : 0 ≤ u*(u-1) := Rat.mul_nonneg (by grind) (by grind)
  by_cases H : τ ≤ u/2
  · have A1 : 0 ≤ (p-τ)*(σ-(u-τ)) :=
      Rat.mul_nonneg (by grind) (by grind)
    have A2 : 0 ≤ (u/2-τ)*(2*p-1-τ-u/2) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  · have A1 : 0 ≤ (p-τ)*(σ-τ) :=
      Rat.mul_nonneg (by grind) (by grind)
    have A2 : 0 ≤ (τ-u/2)*(1+u/2-τ) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

theorem diamond (p q u τ σ : Rat) (hU : u = p+q-2) (hu : 1 ≤ u)
    (hp : u ≤ p) (hq : u ≤ q) (htp : τ ≤ p) (hsq : σ ≤ q)
    (h : τ+σ ≥ u) :
    (3/4)*u ≤ q*τ+p*σ-(min τ σ)-τ*σ := by
  by_cases H : τ ≤ σ
  · rw [min_eq_left H]
    exact diamond_ordered p q u τ σ hU hu hp htp hsq h H
  · rw [min_eq_right (show σ ≤ τ by grind)]
    have H' := diamond_ordered q p u σ τ (by grind) hu hq hsq htp (by grind) (by grind)
    grind

end SmallBooks

#print axioms SmallBooks.pole_small
#print axioms SmallBooks.marked_other_pole
#print axioms SmallBooks.marked_page_pole
#print axioms SmallBooks.merge_debits
#print axioms SmallBooks.two_capped_debits
#print axioms SmallBooks.capScore_mono
#print axioms SmallBooks.width_small
#print axioms SmallBooks.maximum_page_positive
#print axioms SmallBooks.capScore_fine
#print axioms SmallBooks.doubling_bonus
#print axioms SmallBooks.diamond
