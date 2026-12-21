import Std

namespace RankSixNine

theorem wedge_arm_product (A B x y : Rat)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : x ≤ A) (hy : y ≤ B) :
    (B*x+A*y)/2 ≤ A*B := by
  have p := Rat.mul_le_mul_of_nonneg_left hx hB
  have q := Rat.mul_le_mul_of_nonneg_left hy hA
  grind

theorem star_path_attachment (ic i₁ i₂ x₀ x₁ x₂ : Rat)
    (h₁ : 0 ≤ i₁) (h₂ : 0 ≤ i₂)
    (a₀ : x₀+ic ≤ 1) (a₁ : x₁+i₁ ≤ 1) (a₂ : x₂+i₂ ≤ 1) :
    x₀/3+x₁/2+x₂/2 ≤ 4/3-(ic+i₁+i₂)/3 := by
  grind

theorem leaf_ray_budget (u g t v l : Rat)
    (tri : l ≤ u+2*g-t+v/4) (arms : l ≤ u+g+t+v/2) :
    l ≤ u+3*g/2+3*v/8 := by
  grind

theorem matching_retained (U L H p dp dq : Rat)
    (hU : 0 ≤ U) (hp : 0 ≤ p) (heq : dp = p-27)
    (hpair : -(15/4)*U+(H-L)/2 ≤ dp)
    (htriple : dq ≤ (9-U/2)*dp-27*U/2+81*U/2-U/3-2*H+10*L/3) :
    -(509/4)*U+(245/18)*H-(269/18)*L ≤ (290/9)*dp-dq := by
  have q := Rat.mul_nonneg hU hp
  have z := Rat.mul_le_mul_of_nonneg_left hpair (show (0 : Rat) ≤ 209/9 by grind)
  subst dp
  grind

theorem rank_nine_bound
    (u g v l h dp dq g₄ g₅ g₆ r₅ s : Rat)
    (hg₅ : 0 ≤ g₅)
    (hm : -(509/4)*u+(245/18)*h-(269/18)*l ≤ (290/9)*dp-dq)
    (hg₄ : g₄ ≤ 4*g/3-v/3) (hg₆ : 2*g₆ ≤ 5*g₅)
    (hr : r₅ ≤ 6*g) (hl : l ≤ u+3*g/2+3*v/8)
    (hs : (1540/9)*u+(340/3)*g+(290/9)*(dp-g₄)+(65/9)*(g₅-r₅)-dq-g₆ ≤ s) :
    (347/12)*u+(499/108)*g+(2219/432)*v+(245/18)*h ≤ s := by
  grind

theorem rank_nine_equality_obstruction (u g v h s : Rat)
    (hu : 0 ≤ u) (hg : 0 ≤ g) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hs : (347/12)*u+(499/108)*g+(2219/432)*v+(245/18)*h ≤ s) :
    0 ≤ s ∧ (s = 0 → u = 0 ∧ g = 0 ∧ v = 0 ∧ h = 0) := by
  grind

#print axioms wedge_arm_product
#print axioms star_path_attachment
#print axioms leaf_ray_budget
#print axioms matching_retained
#print axioms rank_nine_bound
#print axioms rank_nine_equality_obstruction

end RankSixNine
