import Std

namespace RankSixEight

theorem overlap_price (e u v : Rat) (he : e ≤ 2) (ho : 0 ≤ 4-e-u-v)
    (hs : 0 ≤ u+v) :
    2*(u+v) ≤ (4-e)^2-(4-e-u-v)^2 := by
  have z := Rat.mul_nonneg hs (show 0 ≤ (4-e)+(4-e-u-v)-2 by grind)
  grind

theorem cube_price (u : Rat) (hu : 0 ≤ u) (hv : u ≤ 2) :
    4*u^2 ≤ 6*u^2-u^3 := by
  have sq := Rat.mul_nonneg hu hu
  have z := Rat.mul_nonneg (show 0 ≤ u^2 by grind) (show 0 ≤ 2-u by grind)
  grind

theorem cubic_total_slack (U : Rat) (hu : 0 ≤ U) (hv : U ≤ 16) :
    (4/3)*U^2 ≤ 2*U^2-U^3/24 := by
  have sq := Rat.mul_nonneg hu hu
  have z := Rat.mul_nonneg (show 0 ≤ U^2 by grind) (show 0 ≤ 16-U by grind)
  grind

theorem u_slack (U D₂ : Rat) (hu : 0 ≤ U) (h₂ : D₂ ≤ 2*U) (hR : D₂ ≤ U^2) :
    7*U ≤ 14*U-(19/3)*D₂+(17/6)*U^2 := by
  by_cases hc : U ≤ 2
  · have z := Rat.mul_nonneg hu (show 0 ≤ 2-U by grind)
    grind
  · have z := Rat.mul_nonneg hu (show 0 ≤ U-2 by grind)
    grind

theorem matching_retained (U L H k D₂ p dp dq : Rat)
    (hU : 0 ≤ U) (hp : 0 ≤ p) (heq : dp = p-20)
    (hpair : -(13/4)*U+(H-L)/2+U^2/8+U-D₂/2 ≤ dp)
    (htriple : dq ≤ (8-U/2)*dp-20*U/2+64*U/2-U/3-2*H+10*L/3
                    -k-(4/3)*U^2-2*U+D₂/3)
    (h₂ : D₂ ≤ 2*U) (hR : D₂ ≤ U^2) :
    -(212/3)*U+8*H-(28/3)*L+k+7*U ≤ 20*dp-dq := by
  have q := Rat.mul_nonneg hU hp
  have z := Rat.mul_le_mul_of_nonneg_left hpair (show (0 : Rat) ≤ 12 by grind)
  have w := u_slack U D₂ hU h₂ hR
  subst dp
  grind

theorem exact_complement_charge (q s : Rat) :
    (22-q)*(4/3-s)+(11/2)*q =
      301/6-17*s-(5-q)*(25/6+s) := by
  grind

theorem path_funds (x y z leaf : Rat)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hl : leaf ≤ y+z) :
    0 ≤ 17*(x/3+y/2+z/2)-(14/3)*leaf := by
  grind

theorem triangle_funds (m centers : Rat) (hc : centers ≤ m) :
    (19/2)*m ≤ 17*(m-centers/6)-(14/3)*m := by
  grind

theorem square_nonnegative (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have z := Rat.mul_nonneg h h
    grind
  · have z := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

theorem cubic_cap (a y : Rat) (ha : 0 ≤ a) (hy : 0 ≤ y) :
    y^2*(a-y) ≤ 4*a^3/27 := by
  have z := Rat.mul_nonneg (square_nonnegative (y-2*a/3)) (show 0 ≤ y+a/3 by grind)
  have eq : (y-2*a/3)^2*(y+a/3) = 4*a^3/27-y^2*(a-y) := by grind
  grind

theorem sparse_triangle_guard (rho x : Rat)
    (hr : 0 ≤ rho) (hr₂ : rho ≤ 2) (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    x^2*max 0 ((25/18)*rho-(19/2)*x)/4 ≤ rho^3*(1-x)/600 := by
  have r3 := Rat.mul_nonneg (square_nonnegative rho) hr
  have k := Rat.mul_nonneg (show 0 ≤ rho^3 by grind) (show 0 ≤ 1-x by grind)
  by_cases h : 0 ≤ (25/18)*rho-(19/2)*x
  · rw [show max (0 : Rat) ((25/18)*rho-(19/2)*x) =
                 (25/18)*rho-(19/2)*x by grind]
    have xx : x ≤ 1/3 := by grind
    have cap := cubic_cap ((25/18)*rho) ((19/2)*x)
      (by grind) (by grind)
    have cal : x^2*((25/18)*rho-(19/2)*x)/4 ≤
        (15625/14211126)*rho^3 := by grind
    have z := Rat.mul_nonneg (show 0 ≤ rho^3 by grind) (show 0 ≤ 1-x-2/3 by grind)
    grind
  · rw [show max (0 : Rat) ((25/18)*rho-(19/2)*x) = 0 by grind]
    grind

theorem part_triangle_floor (a x y z : Rat) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : 1 ≤ a+x+y+z) :
    a^2 ≤ (a+x)*(a+y)*(a+z) := by
  have s := square_nonnegative a
  have h₁ := Rat.mul_nonneg s (show 0 ≤ a+x+y+z-1 by grind)
  have h₂ := Rat.mul_nonneg ha (Rat.mul_nonneg hx hy)
  have h₃ := Rat.mul_nonneg ha (Rat.mul_nonneg hx hz)
  have h₄ := Rat.mul_nonneg ha (Rat.mul_nonneg hy hz)
  have h₅ := Rat.mul_nonneg (Rat.mul_nonneg hx hy) hz
  grind

theorem low_cut_payment (rho delta D : Rat) (hr : 0 < rho) (hr₂ : rho ≤ 2)
    (hh : delta < rho/2) (hD : D = 2-rho+delta) :
    rho^3*D/600 < (rho-delta)^2/4 := by
  have r₂ := square_nonnegative rho
  have r₃ := Rat.mul_nonneg r₂ (show 0 ≤ rho by grind)
  have h₁ := Rat.mul_nonneg r₂ (show 0 ≤ 2-rho by grind)
  have h₂ := Rat.mul_nonneg (show 0 ≤ rho^3 by grind) (show 0 ≤ 2-D by grind)
  have h₃ := Rat.mul_nonneg (show 0 ≤ rho-delta-rho/2 by grind)
                  (show 0 ≤ rho-delta+rho/2 by grind)
  have hp : 0 < rho^2 := by
    have := Rat.mul_pos hr hr
    grind
  grind

theorem deficit_payment (rho delta D : Rat) (hr : 0 ≤ rho) (hr₂ : rho ≤ 2)
    (hh : rho/2 ≤ delta) (hD : D ≤ 6) :
    rho^3*D/600 ≤ (2/25)*delta := by
  have r₂ := square_nonnegative rho
  have r₃ := Rat.mul_nonneg r₂ hr
  have h₁ := Rat.mul_nonneg (show 0 ≤ 2-rho by grind) (show 0 ≤ 2+rho by grind)
  have h₂ := Rat.mul_nonneg hr (show 0 ≤ 4-rho^2 by grind)
  have h₃ := Rat.mul_nonneg (show 0 ≤ rho^3 by grind) (show 0 ≤ 6-D by grind)
  grind

theorem final_deficit_guard (U H GP k T S : Rat)
    (hu : 0 ≤ U) (hh : 0 ≤ H) (hg : 0 ≤ GP)
    (hs : 7*U+8*H+k+GP/2-T ≤ S) (ht : T ≤ k+(42/25)*U) :
    (133/25)*U+8*H+GP/2 ≤ S ∧
      (S=0 → U=0 ∧ H=0 ∧ GP=0) := by
  grind

#print axioms overlap_price
#print axioms cube_price
#print axioms cubic_total_slack
#print axioms u_slack
#print axioms matching_retained
#print axioms exact_complement_charge
#print axioms path_funds
#print axioms triangle_funds
#print axioms square_nonnegative
#print axioms cubic_cap
#print axioms sparse_triangle_guard
#print axioms part_triangle_floor
#print axioms low_cut_payment
#print axioms deficit_payment
#print axioms final_deficit_guard

end RankSixEight
