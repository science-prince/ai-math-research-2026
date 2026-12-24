import Lean

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

namespace BalancedCubicWidth

def e2 (a b c : Int) := a*b + a*c + b*c
def e3 (a b c : Int) := a*b*c
def pol (a b c r : Int) := (r-a)*(r-b)*(r-c)

theorem e2_square (a b c : Int) :
    2*e2 a b c = (a+b+c)^2-(a^2+b^2+c^2) := by
  unfold e2
  grind

theorem equal_sum_square_gap (a b c u v w : Int) (h : a+b+c=u+v+w) :
    2*(e2 u v w-e2 a b c)=a^2+b^2+c^2-u^2-v^2-w^2 := by
  have h₁ := e2_square a b c
  have h₂ := e2_square u v w
  rw [h] at h₁
  omega

theorem shifted_e2 (t a b c : Int) :
    e2 (t+a) (t+b) (t+c)=3*t^2+2*t*(a+b+c)+e2 a b c := by
  unfold e2
  grind

theorem shifted_e3 (t a b c : Int) :
    e3 (t+a) (t+b) (t+c)=t^3+t^2*(a+b+c)+t*e2 a b c+e3 a b c := by
  unfold e2 e3
  grind

theorem shifted_product_gap (t a b c u v w : Int) (h : a+b+c=u+v+w) :
    e3 (t+u) (t+v) (t+w)-e3 (t+a) (t+b) (t+c) =
      t*(e2 u v w-e2 a b c)+(e3 u v w-e3 a b c) := by
  rw [shifted_e3, shifted_e3, h]
  grind

theorem polynomial_coeffs (a b c r : Int) :
    pol a b c r = r^3-(a+b+c)*r^2+e2 a b c*r-e3 a b c := by
  unfold pol e2 e3
  grind

theorem low_gap_poly_pos (a b c r : Int) (ha : a<r) (hb : r<b) (hc : r<c) :
    0<pol a b c r := by
  unfold pol
  have h₁ : 0<r-a := by omega
  have h₂ : 0<b-r := by omega
  have h₃ : 0<c-r := by omega
  have h₄ := Int.mul_pos (Int.mul_pos h₁ h₂) h₃
  have h₅ : (r-a)*(r-b)*(r-c)=(r-a)*(b-r)*(c-r) := by grind
  rw [h₅]
  exact h₄

theorem low_gap_poly_nonneg (a b c r : Int) (ha : a≤r) (hb : r≤b) (hc : r≤c) :
    0≤pol a b c r := by
  unfold pol
  have h₁ : 0≤r-a := by omega
  have h₂ : 0≤b-r := by omega
  have h₃ : 0≤c-r := by omega
  have h₄ := Int.mul_nonneg (Int.mul_nonneg h₁ h₂) h₃
  have h₅ : (r-a)*(r-b)*(r-c)=(r-a)*(b-r)*(c-r) := by grind
  rw [h₅]
  exact h₄

theorem high_gap_poly_neg (a b c r : Int) (ha : a<r) (hb : b<r) (hc : r<c) :
    pol a b c r<0 := by
  unfold pol
  have h₁ : 0<r-a := by omega
  have h₂ : 0<r-b := by omega
  have h₃ : r-c<0 := by omega
  exact Int.mul_neg_of_pos_of_neg (Int.mul_pos h₁ h₂) h₃

theorem high_gap_poly_nonpos (a b c r : Int) (ha : a≤r) (hb : b≤r) (hc : r≤c) :
    pol a b c r≤0 := by
  unfold pol
  have h₁ : 0≤r-a := by omega
  have h₂ : 0≤r-b := by omega
  have h₃ : r-c≤0 := by omega
  exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg h₁ h₂) h₃

theorem interlacer_left (u v y z W r : Int)
    (hu : 0<u) (hur : u≤r) (hrv : r≤v) (hvy : v<y) (hyz : y≤z) (hW : z<W) :
    0<pol 0 y z r ∧ 0≤pol u v W r := by
  exact ⟨low_gap_poly_pos 0 y z r (by omega) (by omega) (by omega),
    low_gap_poly_nonneg u v W r hur hrv (by omega)⟩

theorem interlacer_right (u v y z W r : Int)
    (h0 : 0≤r) (huv : u≤v) (hvy : v<y) (hyr : y≤r) (hrz : r≤z) (hW : z<W) :
    pol 0 y z r≤0 ∧ pol u v W r<0 := by
  exact ⟨high_gap_poly_nonpos 0 y z r h0 hyr hrz,
      high_gap_poly_neg u v W r (by omega) (by omega) (by omega)⟩

theorem gap_moduli (u v y z W s d : Int)
    (hs : u+v=s) (ha : y+z=W+s) (hd : d=u*v+W*s-y*z) :
    s^2-4*u*v=(u-v)^2 ∧ (W-s)^2+4*d-4*u*v=(y-z)^2 := by
  constructor
  · rw [← hs]
    grind
  · rw [hd]
    have e : (W-s)^2+4*(u*v+W*s-y*z)-4*u*v=(W+s)^2-4*y*z := by grind
    rw [e, ← ha]
    grind

theorem gap_bounded (u v y z W s d : Int)
    (_hs : u+v=s) (ha : y+z=W+s) (hd : d=u*v+W*s-y*z)
    (hy : y≤W) (hz : z≤W) : d≤u*v := by
  have q := Int.mul_nonneg (show 0≤W-y by omega) (show 0≤W-z by omega)
  have e : (W-y)*(W-z)=y*z-W*s := by
    calc
      _ = W*(W-y-z)+y*z := by grind
      _ = _ := by
        have h : W-y-z = -s := by omega
        rw [h]
        grind
  rw [e] at q
  omega

theorem crossover_left (a b s t : Int)
    (ha : 0≤a) (hs : 0<s) (ht : s≤t) (h : 0<a*s^2-b*s) :
    a*s^2-b*s≤a*t^2-b*t := by
  have h₁ : 0<a*s-b := by
    by_cases hp : 0<a*s-b
    · exact hp
    · have p := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤s by omega) (show a*s-b≤0 by omega)
      have e : s*(a*s-b)=a*s^2-b*s := by grind
      omega
  have p := Int.mul_nonneg ha (show 0≤t by omega)
  have q := Int.mul_nonneg (show 0≤t-s by omega) (show 0≤a*s-b+a*t by omega)
  have e : (t-s)*(a*s-b+a*t)=a*t^2-b*t-(a*s^2-b*s) := by grind
  rw [e] at q
  omega

theorem crossover_right (a b W s t R : Int)
    (ha : 0≤a) (hb : 0≤b) (ht : t≤s) (hs : s≤W) :
    a*((W-s)^2+R)-b*s≤a*((W-t)^2+R)-b*t := by
  have h₁ := Int.mul_nonneg ha (show 0≤2*W-s-t by omega)
  have h₂ := Int.mul_nonneg (show 0≤s-t by omega) (show 0≤a*(2*W-s-t)+b by omega)
  have e : (s-t)*(a*(2*W-s-t)+b)=
      (a*((W-t)^2+R)-b*t)-(a*((W-s)^2+R)-b*s) := by grind
  rw [e] at h₂
  omega

theorem crossover_identity (W d : Int) :
    (W^2+4*d)^2-(W^2-4*d)^2=16*W^2*d := by grind

theorem crossover_upper_formula (n W d : Int) :
    3*(n-2)*(W^2+4*d)^2-8*n*d*(3*W^2+4*d) =
    3*(n-2)*W^4-48*d*W^2+16*(n-6)*d^2 := by grind

theorem monotonic_d_certificate (n W d : Int) :
    3*(n-2)*W^4-16*(n-6)*d^2 =
      3*(n-2)*(W^2-4*d)*(W^2+4*d)+32*n*d^2 := by grind

theorem family_shapes (m : Int) :
    0+(3*m-1)+(3*m+1)=m+m+4*m ∧
    e2 m m (4*m)-e2 0 (3*m-1) (3*m+1)=1 ∧
    e3 m m (4*m)-e3 0 (3*m-1) (3*m+1)=4*m^3 := by
  unfold e2 e3
  grind

theorem family_centered_square (m : Int) :
    (-2*m)^2+(m-1)^2+(m+1)^2=6*m^2+2 ∧
    (-m)^2+(-m)^2+(2*m)^2=6*m^2 := by grind

theorem family_center_boundary (n m : Int) :
    (n-2)*(4*m^3+(2*(n-2)*m^3-n*m-1)) -
      n*(2*(n-2)*m^3-n*m-1+2*m)=2 := by grind

theorem family_center_exact (n m : Int) :
    (n-2)*(4*m^3+(2*(n-2)*m^3-n*m)) -
      n*(2*(n-2)*m^3-n*m+2*m)=0 := by grind

theorem double_shift_diff (a b k : Int) (ha : 0≤a) (hb : 0≤b)
    (h : a≤b) (hk : 0≤k) : a^2+k*a ≤ b^2+k*b := by
  have h₁ := Int.mul_nonneg (show 0≤b-a by omega) (show 0≤b+a+k by omega)
  have e : (b-a)*(b+a+k)=b^2+k*b-(a^2+k*a) := by grind
  omega


theorem odd_sq8 (x : Int) (h : x%2=1) : (x*x)%8=1 := by
  rw [Int.mul_emod]
  have hc : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
  rcases hc with hc|hc|hc|hc <;> simp [hc]

theorem parity_gap_one (a b W s : Int) (_hW : W%4=0)
    (_ha : a%2=(W+s)%2) (_hb : b%2=s%2)
    (h : a*a-b*b=W*W-2*W*s+4) : s%2=0 := by
  by_cases h0 : s%2=0
  · exact h0
  · have o : s%2=1 := by omega
    have ha : a%2=1 := by omega
    have hA := odd_sq8 a ha
    have hb : b%2=1 := by omega
    have hB := odd_sq8 b hb
    have ee : W=4*(W/4) := by omega
    have e : a*a-b*b=8*(2*(W/4)^2-(W/4)*s)+4 := by
      calc
        _ = W*W-2*W*s+4 := h
        _ = _ := by
          conv => lhs; rw [ee]
          grind
    omega

theorem square_diff_one (a b : Int) (ha : 0≤a) (hb : 0≤b)
    (h : a^2-b^2=1) : a=1 ∧ b=0 := by
  have hgt : b<a := by
    by_cases h₁ : b<a
    · exact h₁
    · have h₂ := Int.mul_self_le_mul_self ha (show a≤b by omega)
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul] at h
      omega
  have e : (a-b)*(a+b)=1 := by grind
  have h₁ := Int.mul_le_mul_of_nonneg_left (show 1≤a+b by omega) (show 0≤a-b by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_right (show 1≤a-b by omega) (show 0≤a+b by omega)
  simp only [Int.mul_one, Int.one_mul, e] at h₁ h₂
  omega

theorem same_center_family (u v y z m : Int) (huv : u≤v) (hyz : y≤z)
    (hs : u+v=2*m) (ha : y+z=6*m)
    (hd : e2 u v (4*m)-e2 0 y z=1) :
    u=m ∧ v=m ∧ y=3*m-1 ∧ z=3*m+1 := by
  let a := z-3*m
  let b := v-m
  have hy : y=3*m-a := by dsimp [a]; omega
  have hu : u=m-b := by dsimp [b]; omega
  have hz : z=3*m+a := by dsimp [a]; omega
  have hv : v=m+b := by dsimp [b]; omega
  have hsub : a^2-b^2=1 := by
    rw [hu,hv,hy,hz] at hd
    unfold e2 at hd
    grind
  have hh := square_diff_one a b (by dsimp [a]; omega) (by dsimp [b]; omega) hsub
  omega

def D (u v y z W : Int) (k : Nat) : Int :=
  u^k+v^k+W^k-(0^k+y^k+z^k)

theorem triple_annihilator (u v y z W : Int) (k : Nat) :
    D u v y z W (k+3)-(v+z)*D u v y z W (k+2)+v*z*D u v y z W (k+1) =
    u^k*u*(v-u)*(z-u)+y^k*y*(y-v)*(z-y)+W^k*W*(W-v)*(W-z) := by
  unfold D
  simp only [show ∀ j : Nat, j+3=(j+2).succ by omega,
    show ∀ j : Nat, j+2=(j+1).succ by omega, Nat.add_one, Int.pow_succ, Int.mul_zero]
  grind

theorem shifted_sign_step (f : Nat → Int) (c : Int) (hc : 0≤c) (h0 : f 0≤0)
    (h : ∀ k : Nat, 0≤f (k+1)-c*f k → 0<f (k+2)-c*f (k+1)) :
    ∀ k : Nat, 0≤f (k+1) → 0<f (k+2) := by
  have p : ∀ k : Nat, 0≤f (k+1) → 0≤f (k+1)-c*f k := by
    intro k
    induction k with
    | zero =>
      intro hn
      have hi := Int.mul_nonpos_of_nonneg_of_nonpos hc h0
      omega
    | succ k ih =>
      change 0≤f (k+2) → 0≤f (k+2)-c*f (k+1)
      intro hn
      by_cases hp : 0≤f (k+1)
      · have hi := h k (ih hp)
        omega
      · have hi := Int.mul_nonpos_of_nonneg_of_nonpos hc (show f (k+1)≤0 by omega)
        omega
  intro k hk
  have hi := h k (p k hk)
  have hj := Int.mul_nonneg hc hk
  omega

theorem reserve_rational_cutoff :
    (25:Int)*49*2+8*84*2 < 84*49 := by decide

theorem competing_gaps (n W : Int) :
    ((n-2)*W*(W-2)*3-4*n) -
      ((n-2)*W*(W-4)*3+4*n) = 6*(n-2)*W-8*n := by grind

theorem final_gap_algebra (n W : Int) :
    3*(n-2)*W^3-24*n*W+96*W-(24*(n-2)*W*(W-4)+32*n) =
      3*(n-2)*W^3-24*(n-2)*W^2+24*(3*n-4)*W-32*n := by grind


end BalancedCubicWidth

#print axioms BalancedCubicWidth.e2_square
#print axioms BalancedCubicWidth.equal_sum_square_gap
#print axioms BalancedCubicWidth.shifted_e2
#print axioms BalancedCubicWidth.shifted_e3
#print axioms BalancedCubicWidth.shifted_product_gap
#print axioms BalancedCubicWidth.polynomial_coeffs
#print axioms BalancedCubicWidth.low_gap_poly_pos
#print axioms BalancedCubicWidth.low_gap_poly_nonneg
#print axioms BalancedCubicWidth.high_gap_poly_neg
#print axioms BalancedCubicWidth.high_gap_poly_nonpos
#print axioms BalancedCubicWidth.interlacer_left
#print axioms BalancedCubicWidth.interlacer_right
#print axioms BalancedCubicWidth.gap_moduli
#print axioms BalancedCubicWidth.gap_bounded
#print axioms BalancedCubicWidth.crossover_left
#print axioms BalancedCubicWidth.crossover_right
#print axioms BalancedCubicWidth.crossover_identity
#print axioms BalancedCubicWidth.crossover_upper_formula
#print axioms BalancedCubicWidth.monotonic_d_certificate
#print axioms BalancedCubicWidth.family_shapes
#print axioms BalancedCubicWidth.family_centered_square
#print axioms BalancedCubicWidth.family_center_boundary
#print axioms BalancedCubicWidth.family_center_exact
#print axioms BalancedCubicWidth.double_shift_diff
#print axioms BalancedCubicWidth.odd_sq8
#print axioms BalancedCubicWidth.parity_gap_one
#print axioms BalancedCubicWidth.square_diff_one
#print axioms BalancedCubicWidth.same_center_family
#print axioms BalancedCubicWidth.triple_annihilator
#print axioms BalancedCubicWidth.shifted_sign_step
#print axioms BalancedCubicWidth.reserve_rational_cutoff
#print axioms BalancedCubicWidth.competing_gaps
#print axioms BalancedCubicWidth.final_gap_algebra
