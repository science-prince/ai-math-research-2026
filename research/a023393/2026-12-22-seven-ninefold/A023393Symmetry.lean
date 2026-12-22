import Lean
import Init.Data.Rat
import Init.Grind.Ordered.Rat

/-!
# Exact arithmetic audit for A023393 symmetry bounds
Radii use centiunits. The real-plane angular argument is separate.
-/

namespace A023393Symmetry

def score (d c x y : Int) : Int :=
  d * (x-y)^2 + c*x*y

theorem score_comm (d c x y : Int) : score d c x y = score d c y x := by
  unfold score
  grind

theorem score_secant (d c a b x y : Int) :
    (b-a) * score d c x y +
      (b-a)*d*((b-x)*(x-a)) =
    (b-x)*score d c a y + (x-a)*score d c b y := by
  unfold score
  grind

theorem score_le_endpoints (d c a b x y K : Int)
    (hd : 0 ≤ d) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (hl : score d c a y ≤ K) (hr : score d c b y ≤ K) :
    score d c x y ≤ K := by
  have hba : 0 < b-a := by omega
  have h1 : 0 ≤ b-x := by omega
  have h2 : 0 ≤ x-a := by omega
  have hp : 0 ≤ (b-a)*d*((b-x)*(x-a)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hba) hd) (Int.mul_nonneg h1 h2)
  have he := score_secant d c a b x y
  have h3 := Int.mul_le_mul_of_nonneg_left hl h1
  have h4 := Int.mul_le_mul_of_nonneg_left hr h2
  have h5 : (b-x)*K + (x-a)*K = (b-a)*K := by grind
  have hbnd : (b-a)*score d c x y ≤ (b-a)*K := by omega
  by_cases ht : score d c x y ≤ K
  · exact ht
  · have hh : K < score d c x y := by omega
    have hc := Int.mul_lt_mul_of_pos_left hh hba
    omega

theorem score_le_corners (d c a b e f x y K : Int)
    (hd : 0 ≤ d) (hab : a < b) (hef : e < f)
    (hax : a ≤ x) (hxb : x ≤ b) (hey : e ≤ y) (hyf : y ≤ f)
    (hae : score d c a e ≤ K) (haf : score d c a f ≤ K)
    (hbe : score d c b e ≤ K) (hbf : score d c b f ≤ K) :
    score d c x y ≤ K := by
  apply score_le_endpoints d c a b x y K hd hab hax hxb
  · rw [score_comm d c a y]
    apply score_le_endpoints d c e f y a K hd hef hey hyf
    · simpa only [score_comm d c e a] using hae
    · simpa only [score_comm d c f a] using haf
  · rw [score_comm d c b y]
    apply score_le_endpoints d c e f y b K hd hef hey hyf
    · simpa only [score_comm d c e b] using hbe
    · simpa only [score_comm d c f b] using hbf

theorem seven_low (x y : Int)
    (hx1 : 230 ≤ x) (hx2 : x ≤ 360) (hy1 : 230 ≤ y) (hy2 : y ≤ 380) :
    score 5 1 x y < 5*40000 := by
  have h := score_le_corners 5 1 230 360 230 380 x y 199900
    (by decide) (by decide) (by decide) hx1 hx2 hy1 hy2
    (by decide) (by decide) (by decide) (by decide)
  omega

theorem seven_four (x y : Int)
    (hx1 : 360 ≤ x) (hx2 : x ≤ 528) (hy1 : 360 ≤ y) (hy2 : y ≤ 528) :
    score 1600 81 x y < 1600*40000 := by
  have h := score_le_corners 1600 81 360 528 360 528 x y 60698880
    (by decide) (by decide) (by decide) hx1 hx2 hy1 hy2
    (by decide) (by decide) (by decide) (by decide)
  omega

theorem seven_three (x y : Int)
    (hx1 : 380 ≤ x) (hx2 : x ≤ 528) (hy1 : 380 ≤ y) (hy2 : y ≤ 528) :
    score 100 9 x y < 100*40000 := by
  have h := score_le_corners 100 9 380 528 380 528 x y 3996160
    (by decide) (by decide) (by decide) hx1 hx2 hy1 hy2
    (by decide) (by decide) (by decide) (by decide)
  omega

theorem nine_low (x y : Int)
    (hx1 : 280 ≤ x) (hx2 : x ≤ 436) (hy1 : 280 ≤ y) (hy2 : y ≤ 436) :
    score 8 1 x y < 8*40000 := by
  have h := score_le_corners 8 1 280 436 280 436 x y 316768
    (by decide) (by decide) (by decide) hx1 hx2 hy1 hy2
    (by decide) (by decide) (by decide) (by decide)
  omega

theorem nine_high (x y : Int)
    (hx1 : 436 ≤ x) (hx2 : x ≤ 539) (hy1 : 436 ≤ y) (hy2 : y ≤ 539) :
    score 8 1 x y < 8*40000 := by
  have h := score_le_corners 8 1 436 539 436 539 x y 319876
    (by decide) (by decide) (by decide) hx1 hx2 hy1 hy2
    (by decide) (by decide) (by decide) (by decide)
  omega

def rscore (d c x y : Rat) : Rat :=
  d * (x-y)^2 + c*x*y

theorem rscore_comm (d c x y : Rat) : rscore d c x y = rscore d c y x := by
  unfold rscore
  grind

theorem rscore_secant (d c a b x y : Rat) :
    (b-a) * rscore d c x y +
      (b-a)*d*((b-x)*(x-a)) =
    (b-x)*rscore d c a y + (x-a)*rscore d c b y := by
  unfold rscore
  grind

theorem rscore_le_endpoints (d c a b x y K : Rat)
    (hd : 0 ≤ d) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (hl : rscore d c a y ≤ K) (hr : rscore d c b y ≤ K) :
    rscore d c x y ≤ K := by
  have hba : 0 < b-a := by grind
  have h1 : 0 ≤ b-x := by grind
  have h2 : 0 ≤ x-a := by grind
  have hp : 0 ≤ (b-a)*d*((b-x)*(x-a)) :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hba) hd) (Rat.mul_nonneg h1 h2)
  have he := rscore_secant d c a b x y
  have h3 := Rat.mul_le_mul_of_nonneg_left hl h1
  have h4 := Rat.mul_le_mul_of_nonneg_left hr h2
  have h5 : (b-x)*K + (x-a)*K = (b-a)*K := by grind
  have hbnd : (b-a)*rscore d c x y ≤ (b-a)*K := by grind
  by_cases ht : rscore d c x y ≤ K
  · exact ht
  · have hh : K < rscore d c x y := by grind
    have hc := Rat.mul_lt_mul_of_pos_left hh hba
    grind

theorem rscore_le_corners (d c a b e f x y K : Rat)
    (hd : 0 ≤ d) (hab : a < b) (hef : e < f)
    (hax : a ≤ x) (hxb : x ≤ b) (hey : e ≤ y) (hyf : y ≤ f)
    (hae : rscore d c a e ≤ K) (haf : rscore d c a f ≤ K)
    (hbe : rscore d c b e ≤ K) (hbf : rscore d c b f ≤ K) :
    rscore d c x y ≤ K := by
  apply rscore_le_endpoints d c a b x y K hd hab hax hxb
  · rw [rscore_comm d c a y]
    apply rscore_le_endpoints d c e f y a K hd hef hey hyf
    · simpa only [rscore_comm d c e a] using hae
    · simpa only [rscore_comm d c f a] using haf
  · rw [rscore_comm d c b y]
    apply rscore_le_endpoints d c e f y b K hd hef hey hyf
    · simpa only [rscore_comm d c e b] using hbe
    · simpa only [rscore_comm d c f b] using hbf

theorem sevenLowQ (x y : Rat)
    (hx1 : 23/10 ≤ x) (hx2 : x ≤ 18/5) (hy1 : 23/10 ≤ y) (hy2 : y ≤ 19/5) :
    rscore 1 (1/5) x y < 4 := by
  have h := rscore_le_corners 1 (1/5) (23/10) (18/5) (23/10) (19/5) x y (1999/500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hx1 hx2 hy1 hy2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hk : (0:Rat) < 4 - (1999/500) := by decide +kernel
  grind

theorem sevenFourQ (x y : Rat)
    (hx1 : 18/5 ≤ x) (hx2 : x ≤ 132/25) (hy1 : 18/5 ≤ y) (hy2 : y ≤ 132/25) :
    rscore 1 (81/1600) x y < 4 := by
  have h := rscore_le_corners 1 (81/1600) (18/5) (132/25) (18/5) (132/25) x y (189234/50000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hx1 hx2 hy1 hy2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hk : (0:Rat) < 4 - (189234/50000) := by decide +kernel
  grind

theorem sevenThreeQ (x y : Rat)
    (hx1 : 19/5 ≤ x) (hx2 : x ≤ 132/25) (hy1 : 19/5 ≤ y) (hy2 : y ≤ 132/25) :
    rscore 1 (9/100) x y < 4 := by
  have h := rscore_le_corners 1 (9/100) (19/5) (132/25) (19/5) (132/25) x y (24976/6250)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hx1 hx2 hy1 hy2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hk : (0:Rat) < 4 - (24976/6250) := by decide +kernel
  grind

theorem nineLowQ (x y : Rat)
    (hx1 : 14/5 ≤ x) (hx2 : x ≤ 109/25) (hy1 : 14/5 ≤ y) (hy2 : y ≤ 109/25) :
    rscore 1 (1/8) x y < 4 := by
  have h := rscore_le_corners 1 (1/8) (14/5) (109/25) (14/5) (109/25) x y (9899/2500)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hx1 hx2 hy1 hy2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hk : (0:Rat) < 4 - (9899/2500) := by decide +kernel
  grind

theorem nineHighQ (x y : Rat)
    (hx1 : 109/25 ≤ x) (hx2 : x ≤ 539/100) (hy1 : 109/25 ≤ y) (hy2 : y ≤ 539/100) :
    rscore 1 (1/8) x y < 4 := by
  have h := rscore_le_corners 1 (1/8) (109/25) (539/100) (109/25) (539/100) x y (79969/20000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hx1 hx2 hy1 hy2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hk : (0:Rat) < 4 - (79969/20000) := by decide +kernel
  grind

theorem sin7_upper : (22:Rat)/49 - ((31:Rat)/70)^3/6 + ((22:Rat)/49)^5/120 < 10/23 := by decide +kernel
theorem sin7_lower : (31:Rat)/70 - ((22:Rat)/49)^3/6 > 2/5 := by decide +kernel
theorem sin14_upper : (11:Rat)/49 - ((31:Rat)/140)^3/6 + ((11:Rat)/49)^5/120 < 223/1000 := by decide +kernel
theorem sin14_lower : (31:Rat)/140 - ((11:Rat)/49)^3/6 > 21/100 := by decide +kernel
theorem sin9_lower : (31:Rat)/90 - ((22:Rat)/63)^3/6 > 1/3 := by decide +kernel
theorem phaseSevenPair : 4*((223:Rat)/1000)^2 < 1/5 := by decide +kernel
theorem phaseSevenTriple : ((44:Rat)/147)^2 < 9/100 := by decide +kernel
theorem phaseSevenQuad : ((11:Rat)/49)^2 < 81/1600 := by decide +kernel
theorem phaseNinePair : ((22:Rat)/63)^2 < 1/8 := by decide +kernel
theorem minimumNineRadius : (63:Rat)/22 > 14/5 := by decide +kernel
theorem constructionSevenInnerMiddle : 4 < ((4:Rat)-5/2)^2 + (4*(21/100)^2)*(5/2)*4 := by decide +kernel
theorem constructionSevenMiddleOuter : 4 < ((5:Rat)-4)^2 + (4*(21/100)^2)*4*5 := by decide +kernel
theorem constructionSevenInnerOuter : 4 < ((5:Rat)-5/2)^2 := by decide +kernel
theorem constructionNineInterOrbit : 4 ≤ ((5:Rat)-3)^2 := by decide +kernel

theorem gap3 (a b c L : Int) (hl : a+b+c=L) :
    3*a≤L ∨ 3*b≤L ∨ 3*c≤L := by omega

theorem gap4 (a b c d L : Int) (hl : a+b+c+d=L) :
    4*a≤L ∨ 4*b≤L ∨ 4*c≤L ∨ 4*d≤L := by omega

theorem count7 (low high center : Nat) (hc : center ≤ 1)
    (h0 : low = 0 → high ≤ 3) (h1 : 0 < low → low ≤ 1 ∧ high ≤ 2) :
    7*(low+high)+center ≤ 22 := by
  by_cases hz : low = 0
  · have h := h0 hz
    omega
  · obtain ⟨a,b⟩ := h1 (by omega)
    omega

theorem count9 (lo hi ctr : Nat) (hl : lo ≤ 1) (hh : hi ≤ 1) (hc : ctr ≤ 1) :
    9*(lo+hi)+ctr ≤ 19 := by omega

theorem onlyLargeFiniteOrders :
    ∀ m : Fin 29, 5 ≤ m.val → 28 % m.val = 0 ∨ 27 % m.val = 0 →
      m.val = 7 ∨ m.val = 9 ∨ m.val = 14 ∨ m.val = 27 ∨ m.val = 28 := by decide

theorem onlyLargeOrders (m n c : Nat) (hm : 5 ≤ m) (hc : c ≤ 1)
    (hn : 0 < n) (h : m*n+c = 28) :
    m = 7 ∨ m = 9 ∨ m = 14 ∨ m = 27 ∨ m = 28 := by
  have hmn : m ≤ m*n := by
    have h1 : m*1 ≤ m*n := Nat.mul_le_mul_left m hn
    simpa using h1
  have hmt : m < 29 := by omega
  have hdiv : 28 % m = 0 ∨ 27 % m = 0 := by
    by_cases hz : c = 0
    · have he : m*n = 28 := by omega
      left
      rw [← he, Nat.mul_mod_right]
    · have he : m*n = 27 := by omega
      right
      rw [← he, Nat.mul_mod_right]
  exact onlyLargeFiniteOrders ⟨m,hmt⟩ hm hdiv

end A023393Symmetry
