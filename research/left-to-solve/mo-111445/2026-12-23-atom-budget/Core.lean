import Lean

namespace BandAtom

/-- Scalar algebra behind the Schur complement of a Cauchy kernel. -/
theorem cauchy_num (x y z w : Rat) :
    (x+w)*(z+y) - (z+w)*(x+y) = (x-z)*(y-w) := by grind

def q (d c : Rat) : Rat := d / (d+c)

theorem le_div_iff_pos {x y z : Rat} (hz : 0 < z) : x ≤ y / z ↔ x*z ≤ y := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.div_lt_iff hz]

theorem div_le_iff_pos {x y z : Rat} (hz : 0 < z) : x / z ≤ y ↔ x ≤ y*z := by
  rw [← Rat.not_lt, ← Rat.not_lt, Rat.lt_div_iff hz]

theorem square_nonneg (x : Rat) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have hy : 0 ≤ -x := by grind
    have hp := Rat.mul_nonneg hy hy
    grind

theorem sqdiff (a r w : Rat) :
    (a*a + (r-w)*(r-w)) + (1+2*a) = (1+a)*(1+a)+(r-w)*(r-w) := by grind

theorem q_nonneg (d c : Rat) (hd : 0 ≤ d) (hc : 0 < c) : 0 ≤ q d c := by
  have h : 0 < d+c := by grind
  exact (le_div_iff_pos h).2 (by simpa using hd)

theorem q_pos (d c : Rat) (hd : 0 < d) (hc : 0 < c) : 0 < q d c := by
  have h : 0 < d+c := by grind
  exact (Rat.lt_div_iff h).2 (by simpa using hd)

theorem q_lt_one (d c : Rat) (hd : 0 ≤ d) (hc : 0 < c) : q d c < 1 := by
  have h : 0 < d+c := by grind
  exact (Rat.div_lt_iff h).2 (by grind)

theorem q_diff (x y c : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c) :
    q y c - q x c = c*(y-x) / ((x+c)*(y+c)) := by
  have hx0 : 0 < x+c := by grind
  have hy0 : 0 < y+c := by grind
  have hp : 0 < (x+c)*(y+c) := Rat.mul_pos hx0 hy0
  have h : (q y c-q x c)*((x+c)*(y+c)) = c*(y-x) := calc
    (q y c-q x c)*((x+c)*(y+c))
        = (q y c*(y+c))*(x+c) - (q x c*(x+c))*(y+c) := by grind
    _ = y*(x+c) - x*(y+c) := by
      unfold q
      rw [Rat.div_mul_cancel (Rat.ne_of_gt hy0), Rat.div_mul_cancel (Rat.ne_of_gt hx0)]
    _ = c*(y-x) := by grind
  apply Rat.le_antisymm
  · exact (le_div_iff_pos hp).2 (by rw [h]; exact Rat.le_refl)
  · exact (div_le_iff_pos hp).2 (by rw [h]; exact Rat.le_refl)

theorem q_strict {x y c : Rat} (hx : 0 ≤ x) (hxy : x < y) (hc : 0 < c) :
    q x c < q y c := by
  have hy : 0 ≤ y := by grind
  have hx0 : 0 < x+c := by grind
  have hy0 : 0 < y+c := by grind
  have hp := Rat.mul_pos hx0 hy0
  have ht : 0 < c*(y-x) := Rat.mul_pos hc (by grind)
  have hq : 0 < c*(y-x)/((x+c)*(y+c)) := (Rat.lt_div_iff hp).2 (by simpa using ht)
  have he := q_diff x y c hx hy hc
  grind

theorem q_mono {x y c : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (hc : 0 < c) :
    q x c ≤ q y c := by
  by_cases h : x = y
  · subst y; exact Rat.le_refl
  · exact Rat.le_of_lt (q_strict hx (Rat.lt_of_le_of_ne hxy h) hc)

theorem dist_inside (b w : Rat) : (b-w)*(b-w) - (b-b)*(b-b) = (b-w)*(b-w) := by grind

/-- Above the band, compare with the right endpoint. -/
theorem dist_above (b B w : Rat) :
    (b-w)*(b-w) - (b-B)*(b-B) = (B-w)*(2*(b-B)+(B-w)) := by grind

/-- Below the band, compare with the left endpoint. -/
theorem dist_below (b L w : Rat) :
    (b-w)*(b-w) - (b-L)*(b-L) = (w-L)*(2*(L-b)+(w-L)) := by grind

theorem dist_outside_linear {a t W : Rat} (ht : 0 ≤ t) (hW : t ≤ W) :
    (2*a)*t ≤ t*(2*a+t) ∧ t*(2*a+t) ≤ (2*a+W)*t := by
  constructor
  · have h := Rat.mul_nonneg ht ht
    grind
  · have h := Rat.mul_le_mul_of_nonneg_right hW ht
    grind

def prod : List Rat → Rat
  | [] => 1
  | x::xs => x * prod xs

def powN (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => x * powN x n

theorem powN_nonneg {x : Rat} (h : 0 ≤ x) (n : Nat) : 0 ≤ powN x n := by
  induction n with
  | zero => change (0 : Rat) ≤ 1; decide
  | succ n ih => exact Rat.mul_nonneg h ih

theorem powN_pos {x : Rat} (h : 0 < x) (n : Nat) : 0 < powN x n := by
  induction n with
  | zero => change (0 : Rat) < 1; decide
  | succ n ih => exact Rat.mul_pos h ih

theorem powN_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    powN a n ≤ powN b n := by
  induction n with
  | zero => simp [powN]
  | succ n ih =>
    change a * powN a n ≤ b * powN b n
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ih ha)
      (Rat.mul_le_mul_of_nonneg_right hab (powN_nonneg (Rat.le_trans ha hab) n))

theorem powN_mul (a b : Rat) (n : Nat) :
    powN (a*b) n = powN a n * powN b n := by
  induction n with
  | zero => simp [powN]
  | succ n ih =>
    simp only [powN, ih]
    grind

theorem prod_lower {r : Rat} (hr : 0 ≤ r) (xs : List Rat) (hx : ∀ z ∈ xs, r ≤ z) :
    powN r xs.length ≤ prod xs := by
  induction xs with
  | nil => simp [powN, prod]
  | cons y ys ih =>
    have hy : r ≤ y := hx y (by simp)
    have hys : ∀ z ∈ ys, r ≤ z := fun z hz => hx z (by simp [hz])
    change r * powN r ys.length ≤ y * prod ys
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hy (powN_nonneg hr _))
      (Rat.mul_le_mul_of_nonneg_left (ih hys) (Rat.le_trans hr hy))

/-- A single selected factor suffices for a quantitative product gap. -/
theorem prod_gap {r z : Rat} (hr : 0 ≤ r) (xs : List Rat)
    (hx : ∀ y ∈ xs, r ≤ y) (hz : z ∈ xs) :
    (z-r)*powN r (xs.length-1) ≤ prod xs-powN r xs.length := by
  induction xs with
  | nil => simp at hz
  | cons y ys ih =>
    have hy : r ≤ y := hx y (by simp)
    have hys : ∀ x ∈ ys, r ≤ x := fun x hx' => hx x (by simp [hx'])
    simp only [List.mem_cons] at hz
    have hp := prod_lower hr ys hys
    have hn : 0 ≤ prod ys := Rat.le_trans (powN_nonneg hr _) hp
    simp only [List.length_cons, Nat.add_sub_cancel, powN, prod]
    rcases hz with rfl | hz
    · have h := Rat.mul_le_mul_of_nonneg_left hp (Rat.le_trans hr hy)
      grind
    · have hw := ih hys hz
      have hpw : powN r ys.length = r * powN r (ys.length-1) := by
        cases ys with
        | nil => simp at hz
        | cons k ks => simp [powN]
      have h₁ := Rat.mul_le_mul_of_nonneg_left hw hr
      have h₂ := Rat.mul_le_mul_of_nonneg_right hy hn
      calc
        (z-r)*powN r ys.length = r*((z-r)*powN r (ys.length-1)) := by
          rw [hpw]
          grind
        _ ≤ r*(prod ys-powN r ys.length) := h₁
        _ = r*prod ys-r*powN r ys.length := by grind
        _ ≤ y*prod ys-r*powN r ys.length := by grind

theorem prod_gap_strict {r z : Rat} (hr : 0 < r) (xs : List Rat)
    (hx : ∀ y ∈ xs, r ≤ y) (hz : z ∈ xs) (h : r < z) :
    powN r xs.length < prod xs := by
  have hg := prod_gap (Rat.le_of_lt hr) xs hx hz
  have hp : 0 < (z-r)*powN r (xs.length-1) := Rat.mul_pos (by grind) (powN_pos hr _)
  grind

/-- Linear separation of the closest permitted frequency. -/
theorem linear_cap {d s m gamma C : Rat} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hC : 0 ≤ C) (hd : C*s ≤ d) (n : Nat)
    (hgn : gamma ≤ m*powN s n) :
    powN C n * gamma ≤ m*powN d n := by
  have hd' := powN_mono (Rat.mul_nonneg hC hs) hd n
  rw [powN_mul] at hd'
  have hp := Rat.mul_le_mul_of_nonneg_left hgn (powN_nonneg hC n)
  have hq := Rat.mul_le_mul_of_nonneg_left hd' hm
  grind

/-- Quadratic separation of the closest permitted frequency. -/
theorem quadratic_cap {d s m gamma C : Rat} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hC : 0 ≤ C) (hg : 0 ≤ gamma) (hd : C*(s*s) ≤ d) (n : Nat)
    (hgn : gamma ≤ m*powN s n) :
    powN C n * (gamma*gamma) ≤ (m*m)*powN d n := by
  have hsp := Rat.mul_nonneg hs hs
  have hd' := powN_mono (Rat.mul_nonneg hC hsp) hd n
  rw [powN_mul, powN_mul] at hd'
  have h₀ := Rat.mul_le_mul_of_nonneg_left hgn hg
  have h₁ := Rat.mul_le_mul_of_nonneg_right hgn (Rat.mul_nonneg hm (powN_nonneg hs n))
  have h₂ := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h₀ h₁) (powN_nonneg hC n)
  have h₃ := Rat.mul_le_mul_of_nonneg_left hd' (Rat.mul_nonneg hm hm)
  grind

end BandAtom


#print axioms BandAtom.cauchy_num
#print axioms BandAtom.le_div_iff_pos
#print axioms BandAtom.div_le_iff_pos
#print axioms BandAtom.square_nonneg
#print axioms BandAtom.sqdiff
#print axioms BandAtom.q_nonneg
#print axioms BandAtom.q_pos
#print axioms BandAtom.q_lt_one
#print axioms BandAtom.q_diff
#print axioms BandAtom.q_strict
#print axioms BandAtom.q_mono
#print axioms BandAtom.dist_inside
#print axioms BandAtom.dist_above
#print axioms BandAtom.dist_below
#print axioms BandAtom.dist_outside_linear
#print axioms BandAtom.powN_nonneg
#print axioms BandAtom.powN_pos
#print axioms BandAtom.powN_mono
#print axioms BandAtom.powN_mul
#print axioms BandAtom.prod_lower
#print axioms BandAtom.prod_gap
#print axioms BandAtom.prod_gap_strict
#print axioms BandAtom.linear_cap
#print axioms BandAtom.quadratic_cap
