import Std
namespace DeeperSevenNoRainbowFour

def C (u : Rat) : Rat := 7/8+9*u/8
def P (u : Rat) : Rat := 5/6-u/2
def F (u d2 : Rat) : Rat :=
  29*u/8+17*u^2/16+u^3/48-(25/12+u/4)*d2

theorem matching_pay (u d2 l h k dp dq : Rat)
    (h2 : dp = -(7/4)*u+u^2/8-d2/2+(h-l)/2)
    (h3 : dq ≤ (7-u/2)*dp-7*u+(49/2)*u-(7/4)*u^2+u^3/24
                    -u/3-2*h+(10/3)*l-k+d2/3-2*u) :
    (209/24)*u+(21/16)*u^2+u^3/48-(25/12+u/4)*d2
         +(15/4+u/4)*h-(61/12+u/4)*l+k ≤ 30*u+(21/2)*dp-dq := by
  rw [h2] at h3 ⊢
  grind

theorem combined_pay (u d2 h k l g t dp dq x S : Rat)
    (hu : 0 ≤ u) (hS : 30*u+(21/2)*dp-dq+11*(g+2*t)+x ≤ S)
    (hM : (209/24)*u+(21/16)*u^2+u^3/48-(25/12+u/4)*d2
            +(15/4+u/4)*h-(61/12+u/4)*l+k ≤ 30*u+(21/2)*dp-dq)
    (hL : l ≤ u+2*g+(9/2)*t) :
    F u d2+(15/4+u/4)*h+k+P u*g-C u*t+x ≤ S := by
  have hm := Rat.mul_nonneg (show 0 ≤ 61/12+u/4 by grind)
                           (show 0 ≤ u+2*g+(9/2)*t-l by grind)
  unfold F P C
  grind

theorem light_triangle (z D t K : Rat)
    (hz : 0 ≤ z) (hD : D ≤ 1/2+z) (hD' : D ≤ 1)
    (ht : t ≤ 1/2-D/12) (hK : 1-5*D/8 ≤ K)
    (hC : 0 ≤ 23/16-(15/4)*z) :
    (23/16-(15/4)*z)*t + 11/384 ≤ K := by
  have a := Rat.mul_nonneg hC (show 0 ≤ 1/2-D/12-t by grind)
  have b := Rat.mul_nonneg hz (show 0 ≤ 1-D by grind)
  grind

theorem triangle_floor (D a x y z : Rat)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z=D) (hA : a=1-D/2) :
    1-5*D/8 ≤ (a+x)*(a+y)*(a+z) := by
  have b : 0 ≤ (1-D)^2 := by
    by_cases hh : 0 ≤ 1-D
    · have := Rat.mul_nonneg hh hh
      grind
    · have := Rat.mul_nonneg (show 0 ≤ D-1 by grind) (show 0 ≤ D-1 by grind)
      grind
  have k := Rat.mul_nonneg hD b
  have h₁ := Rat.mul_nonneg ha (Rat.mul_nonneg hx hy)
  have h₂ := Rat.mul_nonneg ha (Rat.mul_nonneg hx hz)
  have h₃ := Rat.mul_nonneg ha (Rat.mul_nonneg hy hz)
  have h₄ := Rat.mul_nonneg (Rat.mul_nonneg hx hy) hz
  have eq : (a+x)*(a+y)*(a+z) = a^3+a^2*D+a*(x*y)+a*(x*z)+a*(y*z)+x*y*z := by
    rw [← hs]
    grind
  have eq' : a^3+a^2*D = 1-5*D/8+D*(1-D)^2/8 := by
    rw [hA]
    grind
  rw [eq,eq']
  grind

theorem small_F (u : Rat) (hu : 0 ≤ u) (h2 : u ≤ 2) : 2*u/3 ≤ F u (u^2) := by
  have l := Rat.mul_nonneg hu (show 0 ≤ 2-u by grind)
  have z := Rat.mul_nonneg (show 0 ≤ u*(2-u) by grind)
                        (show 0 ≤ 71/48+11*u/48 by grind)
  unfold F
  grind

theorem compact_F (u : Rat) (hl : 1/2 ≤ u) (hr : u ≤ 2) : 4/3 ≤ F u (u^2) := by
  have z := Rat.mul_nonneg (Rat.mul_nonneg
    (show 0 ≤ u-1/2 by grind) (show 0 ≤ 2-u by grind))
    (show 0 ≤ 51/32+11*u/48 by grind)
  unfold F
  grind

theorem max_part_budget (u M d2 B : Rat)
    (hu : 1/2 ≤ u) (hM : M ≤ B) (hd : d2 ≤ M*u) :
    F u (B*u)-C u*(2-B)/4 ≤ F u d2-C u*(2-M)/4 := by
  have a := Rat.mul_nonneg (show 0 ≤ 25/12+u/4 by grind)
                           (show 0 ≤ M*u-d2 by grind)
  have sq := Rat.mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ u by grind)
  have b := Rat.mul_nonneg (show 0 ≤ B-M by grind)
    (show 0 ≤ u*(25/12+u/4)-C u/4 by unfold C; grind)
  unfold F C at *
  grind

theorem central_heavy_part (u : Rat) (hu : 1/2 ≤ u) (h2 : u ≤ 2) :
    0 < F u (u^2)-C u*(2-u)/4-max 0 (-P u)*(14-u)/4 := by
  have f := compact_F u hu h2
  by_cases hu' : u ≤ 5/3
  · have hmax : max 0 (-P u)=0 := by unfold P; grind
    rw [hmax]
    have p := Rat.mul_nonneg (show 0 ≤ 11/4-C u by unfold C; grind)
      (show 0 ≤ 2-u by grind)
    unfold C P at *
    grind
  · have hmax : max 0 (-P u)=-P u := by unfold P; grind
    rw [hmax]
    have p := Rat.mul_nonneg (show 0 ≤ 25/8-C u by unfold C; grind)
      (show 0 ≤ 2-u by grind)
    have q := Rat.mul_nonneg (show 0 ≤ 1/6+P u by unfold P; grind)
      (show 0 ≤ 14-u by grind)
    unfold C P at *
    grind

theorem large_path_pay (u : Rat) (hu : 2 ≤ u) :
    5/6 ≤ F u (2*u)+P u*(14-u)/4 := by
  have h0 : 0 ≤ u-2 := by grind
  have z := Rat.mul_nonneg h0 h0
  have z2 := Rat.mul_nonneg h0 (show 0 ≤ (u-2)^2 by grind)
  unfold F P
  grind

theorem scattered_deficit (u : Rat) (hu : 1/2 ≤ u) (h3 : u ≤ 3) :
    37/5760 ≤ F u ((7/30+3*u/10)*u)-C u*(14-u)/12 := by
  have sq := Rat.mul_nonneg (show 0 ≤ u by grind) (show 0 ≤ u by grind)
  have z := Rat.mul_nonneg (show 0 ≤ u^2 by grind) (show 0 ≤ 3-u by grind)
  have y := Rat.mul_nonneg (show 0 ≤ u-1/2 by grind) (show 0 ≤ u+1/2 by grind)
  unfold F C
  grind

theorem large_triangle_pay (u : Rat) (hu : 3 ≤ u) :
    5/48 ≤ F u (2*u)-C u*(14-u)/12 := by
  have h0 : 0 ≤ u-3 := by grind
  have z := Rat.mul_nonneg h0 h0
  have z2 := Rat.mul_nonneg h0 (show 0 ≤ (u-3)^2 by grind)
  unfold F C
  grind

#print axioms matching_pay
#print axioms combined_pay
#print axioms light_triangle
#print axioms triangle_floor
#print axioms small_F
#print axioms compact_F
#print axioms max_part_budget
#print axioms central_heavy_part
#print axioms large_path_pay
#print axioms scattered_deficit
#print axioms large_triangle_pay
end DeeperSevenNoRainbowFour
