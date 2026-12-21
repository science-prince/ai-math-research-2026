import Std
namespace RankSixSupport

def scale (n : Int) : Int := 36*(n-3)
def C2 (n : Int) : Int := 8*(n-3)*(n-2)*(n-4)*(n-5)*(n+2)
def C3 (n : Int) : Int := 12*(n-3)*(n-4)*(n-5)*(2*n-1)
def C4 (n : Int) : Int := 12*(n-4)*(n-5)*(4*n-7)
def C5 (n : Int) : Int := 30*(n-5)*(2*n-5)
def C0 (n : Int) : Int := C4 n-n*scale n
def D4a (n : Int) : Int := 2*C2 n-C0 n*(2*n-1)-2*scale n*n^2-12*scale n
def D2b (n : Int) : Int := 2*C3 n-2*(n-3)*C5 n-3*C4 n-2*C0 n-480*(n-3)
def D8v (n : Int) : Int := 4*C4 n-C0 n-240*(n-3)

theorem a_shift (x : Int) :
    D4a (x+10) = 4*(4*x^5+128*x^4+1562*x^3+9016*x^2+24156*x+22824) := by
  unfold D4a C0 C4 C2 scale
  grind
theorem b_shift (x : Int) :
    D2b (x+10) = 12*(4*x^4+80*x^3+538*x^2+1303*x+545) := by
  simp only [D2b,C0,C3,C4,C5,scale]
  grind
theorem v_shift (x : Int) :
    D8v (x+10) = 12*(12*x^3+234*x^2+1480*x+3040) := by
  unfold D8v C0 C4 scale
  grind
theorem c0_shift (x : Int) :
    C0 (x+10) = 12*(4*x^3+74*x^2+432*x+780) := by
  unfold C0 C4 scale
  grind
theorem c5_shift (x : Int) :
    2*C5 (x+10)-5*scale (x+10) = 12*(10*x^2+110*x+270) := by
  unfold C5 scale
  grind
theorem coefficients_positive (n : Int) (hn : 10 ≤ n) :
    0 < scale n ∧ 0 < D4a n ∧ 0 < D2b n ∧ 0 < D8v n ∧
    0 < C0 n ∧ 5*scale n < 2*C5 n := by
  let x := n-10
  have sx : 0 ≤ x := by dsimp [x]; omega
  have q2 : 0 ≤ x^2 := Int.pow_nonneg sx
  have q3 : 0 ≤ x^3 := Int.pow_nonneg sx
  have q4 : 0 ≤ x^4 := Int.pow_nonneg sx
  have q5 : 0 ≤ x^5 := Int.pow_nonneg sx
  have he : n = x+10 := by dsimp [x]; omega
  rw [he, a_shift, b_shift, v_shift, c0_shift]
  have hk := c5_shift x
  unfold scale at *
  omega

theorem interface_product (a b w : Rat)
    (ha : 0 ≤ 1-a) (hb : 0 ≤ 1-b)
    (hwa : w ≤ 1-a) (hwb : w ≤ 1-b) :
    w * max (1-a) (1-b) ≤ (1-a)*(1-b) := by
  by_cases h : 1-a ≤ 1-b
  · rw [show max (1-a) (1-b) = 1-b by grind]
    exact Rat.mul_le_mul_of_nonneg_right hwa hb
  · rw [show max (1-a) (1-b) = 1-a by grind]
    have y := Rat.mul_le_mul_of_nonneg_right hwb ha
    grind

theorem pair_moment_assembly
    (c d n U L H p p₀ dp dq : Rat)
    (hU : 0 ≤ U) (hp : 0 ≤ p) (hc : 0 ≤ c) (hd : d = c+n)
    (heq : dp = p-p₀)
    (hdp : -(n-3/2)*U/2+(H-L)/2 ≤ dp)
    (hdq : dq ≤ (n-U/2)*dp-U*p₀/2+n^2*U/2-U/3-2*H+10*L/3) :
    (-(c)*(n-3/2)/2-n^2/2+1/3)*U+(c/2+2)*H-(c/2+10/3)*L
       ≤ d*dp-dq := by
  have hpU := Rat.mul_nonneg hU hp
  have hb := Rat.mul_le_mul_of_nonneg_left hdp hc
  subst d
  subst dp
  grind

theorem paper_assembly
    (c₂ c₃ c₄ c₅ c₀ n U L H g t V dp dq u₄ u₅ u₆ r₅ s : Rat)
    (hc4 : 0 ≤ c₄) (hc5 : 5/2 ≤ c₅) (hl : 0 ≤ c₀/2+10/3) (h5 : 0 ≤ u₅)
    (hm :
      (-(c₀)*(n-3/2)/2-n^2/2+1/3)*U+(c₀/2+2)*H-(c₀/2+10/3)*L
         ≤ c₄*dp-dq)
    (h4 : 2*u₄ ≤ 3*g-V) (h6 : 2*u₆ ≤ 5*u₅)
    (hr : r₅ ≤ (n-3)*g)
    (hL : L ≤ U+2*g-t+V/4)
    (hs : c₂*U/2+c₃*g+c₄*(dp-u₄)+c₅*(u₅-r₅)-dq-u₆ ≤ s) :
    (c₂/2-c₀*(n-1/2)/2-n^2/2-3)*U
      + (c₃-(n-3)*c₅-3*c₄/2-2*(c₀/2+10/3))*g
      + (c₄/2-(c₀/2+10/3)/4)*V + (c₀/2+10/3)*t + (c₀/2+2)*H ≤ s := by
  have hh4 := Rat.mul_le_mul_of_nonneg_left h4 hc4
  have hh5 := Rat.mul_le_mul_of_nonneg_right hc5 h5
  have hhr := Rat.mul_le_mul_of_nonneg_left hr (show 0 ≤ c₅ by grind)
  have hhL := Rat.mul_le_mul_of_nonneg_left hL hl
  grind

theorem nine_check :
    12*D4a 9 = 347*4*scale 9 ∧
    9*D2b 9 = -74*2*scale 9 ∧
    8*D8v 9 = 99*8*scale 9 ∧
    0 ≤ C4 9 ∧ 0 ≤ C0 9 ∧ 5*scale 9 ≤ 2*C5 9 := by decide

#print axioms coefficients_positive
#print axioms interface_product
#print axioms pair_moment_assembly
#print axioms paper_assembly
#print axioms nine_check
end RankSixSupport
