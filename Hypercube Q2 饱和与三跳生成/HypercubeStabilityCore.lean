import Lean
set_option maxHeartbeats 1000000
namespace HypercubeStabilityCore

def slack (a b : Rat) : Rat :=
  (3 / 4) * ((a - b) ^ 2 + a * (1 - a - b))

theorem finite_dual_identity (a b : Rat) :
    a + b / 2 =
      a / 4 + (11 / 4) * (a * b) +
        (1 / 2) * (b * (1 - a - (3 / 2) * b)) + slack a b := by
  unfold slack
  grind

theorem nonnegative_slack {a b : Rat} (ha : 0 ≤ a) (hab : a + b ≤ 1) :
    0 ≤ slack a b := by
  have h₀ : 0 ≤ 1 - a - b := by grind
  exact Rat.mul_nonneg (by grind) (Rat.add_nonneg Lean.Grind.OrderedRing.sq_nonneg (Rat.mul_nonneg ha h₀))

theorem imbalance_control {a b : Rat} (ha : 0 ≤ a) (hab : a + b ≤ 1) :
    (3 / 4) * (a - b) ^ 2 ≤ slack a b := by
  have h₀ : 0 ≤ 1 - a - b := by grind
  have hp := Rat.mul_nonneg ha h₀
  unfold slack
  grind

theorem low_support_control {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 1 / 4) :
    (3 / 16) * a ≤ slack a b := by
  have hp := Rat.mul_nonneg ha ((Rat.le_iff_sub_nonneg b (1 / 4)).mp hb)
  have h : slack a b - (3 / 16) * a =
      (9 / 4) * (a * (1 / 4 - b)) + (3 / 4) * b ^ 2 := by
    unfold slack
    grind
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  rw [h]
  exact Rat.add_nonneg (Rat.mul_nonneg (by grind) hp)
    (Rat.mul_nonneg (by grind) Lean.Grind.OrderedRing.sq_nonneg)

private theorem div_le_from_cross {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [Rat.div_def, Rat.div_def]
  apply (Lean.Grind.Field.IsOrdered.le_mul_inv_iff_mul_le _ _ hd).2
  apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right hb).1
  have hne : b ≠ 0 := by grind
  have hcan := Rat.mul_inv_cancel b hne
  have heq : a * b⁻¹ * d * b = a * d := by grind
  rw [heq]
  exact h

theorem harmonic_pointwise {d h k : Rat}
    (hd : 0 < d) (hh : 0 ≤ h) (hk : 0 ≤ k) (hhk : 0 < h + k)
    (hcap : h + k ≤ d) :
    h * k / d ≤ h * k / (h + k) := by
  exact div_le_from_cross hd hhk (Rat.mul_le_mul_of_nonneg_left hcap (Rat.mul_nonneg hh hk))

theorem lower_at_rational_threshold (u k : Rat)
    (hu : (49 : Rat) / 50 ≤ u) (hk : k ≤ (203 : Rat) / 100)
    (hgap : u < k) :
    (294 : Rat) / 125 ≤ u + (3 / 2) * (u ^ 2 / (k - u)) := by
  have hpos : 0 < k - u := (Rat.lt_iff_sub_pos u k).mp hgap
  have hcap : k - u ≤ (21 : Rat) / 20 := by grind
  have hplus : 0 ≤ u + (49 : Rat) / 50 := by grind
  have hmul := Rat.mul_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hu) hplus
  have hs : ((49 : Rat) / 50) ^ 2 ≤ u ^ 2 := by grind
  have hf : ((49 : Rat) / 50) ^ 2 / (21 / 20) ≤ u ^ 2 / (k - u) := by
    have hcross : ((49 : Rat) / 50) ^ 2 * (k - u) ≤ u ^ 2 * (21 / 20) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hcap Lean.Grind.OrderedRing.sq_nonneg)
        (Rat.mul_le_mul_of_nonneg_right hs (by grind))
    exact div_le_from_cross (by grind) hpos hcross
  grind

theorem exact_gap_certificate :
    0 < (294 : Rat) / 125 - 203 / 100 ∧
    ((294 : Rat) / 125 - 203 / 100) ^ 2 - 503 / 5000 = 771 / 250000 := by
  grind

#print axioms finite_dual_identity
#print axioms nonnegative_slack
#print axioms imbalance_control
#print axioms low_support_control
#print axioms harmonic_pointwise
#print axioms lower_at_rational_threshold
#print axioms exact_gap_certificate

theorem optimized_support_control {a b : Rat} (ha : 0 ≤ a) (hb : b ≤ 17 / 80) :
    (87 / 320) * a ≤ slack a b := by
  have hp := Rat.mul_nonneg ha ((Rat.le_iff_sub_nonneg b (17 / 80)).mp hb)
  have h : slack a b - (87 / 320) * a =
      (9 / 4) * (a * (17 / 80 - b)) + (3 / 4) * b ^ 2 := by
    unfold slack
    grind
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  rw [h]
  exact Rat.add_nonneg (Rat.mul_nonneg (by grind) hp)
    (Rat.mul_nonneg (by grind) Lean.Grind.OrderedRing.sq_nonneg)

theorem optimized_lower_certificate :
    (10739 : Rat) / 10875 +
        (3 / 2) * (((10739 : Rat) / 10875) ^ 2 / ((254 : Rat) / 125 - 10739 / 10875))
        - 191 / 80 = 152629 / 395293200 := by grind

theorem optimized_upper_certificate :
    0 < (191 : Rat) / 80 - 254 / 125 ∧
    ((191 : Rat) / 80 - 254 / 125) ^ 2 - 1184 / 9375 = 1043 / 12000000 := by
  grind

#print axioms optimized_support_control
#print axioms optimized_lower_certificate
#print axioms optimized_upper_certificate

namespace FiniteSums

def sumHL : List (Rat × Rat) → Rat
  | [] => 0
  | (x,y) :: xs => x*y + sumHL xs

def sumH2 : List (Rat × Rat) → Rat
  | [] => 0
  | (x,_) :: xs => x^2 + sumH2 xs

def sumL2 : List (Rat × Rat) → Rat
  | [] => 0
  | (_,y) :: xs => y^2 + sumL2 xs

private theorem sumH2_nonneg (xs : List (Rat × Rat)) : 0 ≤ sumH2 xs := by
  induction xs with
  | nil => grind [sumH2]
  | cons h t ih =>
    rcases h with ⟨x,y⟩
    exact Rat.add_nonneg Lean.Grind.OrderedRing.sq_nonneg ih

private theorem sumHL_zero (xs : List (Rat × Rat)) (h : sumH2 xs = 0) :
    sumHL xs = 0 := by
  induction xs with
  | nil => grind [sumHL]
  | cons hd tl ih =>
    rcases hd with ⟨x,y⟩
    change x^2 + sumH2 tl = 0 at h
    have h1 := sumH2_nonneg tl
    have h2 : 0 ≤ x^2 := Lean.Grind.OrderedRing.sq_nonneg
    have hz : x = 0 := by
      by_cases hx : x = 0
      · exact hx
      · have h3 : 0 < x^2 := Lean.Grind.OrderedRing.sq_pos hx
        grind
    have h3 : sumH2 tl = 0 := by grind
    have h4 := ih h3
    change x*y + sumHL tl = 0
    grind

private theorem finiteSOS (xs : List (Rat × Rat)) (t : Rat) :
    0 ≤ t^2 * sumH2 xs - 2*t*sumHL xs + sumL2 xs := by
  induction xs with
  | nil => simp only [sumH2, sumHL, sumL2]; grind
  | cons hd tl ih =>
    rcases hd with ⟨x,y⟩
    change 0 ≤ t^2 * (x^2+sumH2 tl) - 2*t*(x*y+sumHL tl) + (y^2+sumL2 tl)
    have hs : 0 ≤ (t*x-y)^2 := Lean.Grind.OrderedRing.sq_nonneg
    have ha := Rat.add_nonneg hs ih
    grind

theorem finite_cauchy (xs : List (Rat × Rat)) :
    sumHL xs ^ 2 ≤ sumH2 xs * sumL2 xs := by
  by_cases hx : sumH2 xs = 0
  · have hu := sumHL_zero xs hx
    rw [hx, hu]
    grind
  · have hn := sumH2_nonneg xs
    let t := sumHL xs / sumH2 xs
    have hc : t * sumH2 xs = sumHL xs := by
      dsimp [t]
      rw [Rat.div_def]
      have hi := Rat.mul_inv_cancel _ hx
      grind
    have hh := Rat.mul_nonneg hn (finiteSOS xs t)
    have eqMul :
        sumH2 xs * (t^2 * sumH2 xs - 2*t*sumHL xs + sumL2 xs) =
          sumH2 xs * sumL2 xs - sumHL xs ^ 2 := by
      grind
    rw [eqMul] at hh
    exact (Rat.le_iff_sub_nonneg _ _).mpr hh

#print axioms finite_cauchy

structure Slot where
  h : Rat
  k : Rat
  hRange : 0 ≤ h
  kRange : 0 ≤ k
  totalPos : 0 < h+k

def slotK : List Slot → Rat
  | [] => 0
  | x :: t => x.k + slotK t  -- high-to-low incidence weight

def slotT : List Slot → Rat
  | [] => 0
  | x :: t => x.h+x.k + slotT t

def slotM : List Slot → Rat
  | [] => 0
  | x :: t => x.k^2/(x.h+x.k) + slotM t

def slotF : List Slot → Rat
  | [] => 0
  | x :: t => x.h*x.k/(x.h+x.k) + slotF t

private theorem slotCauchySOS (xs : List Slot) (r : Rat) :
    0 ≤ slotM xs - 2*r*slotK xs + r^2*slotT xs := by
  induction xs with
  | nil => simp only [slotK, slotT, slotM]; grind
  | cons x t ih =>
    let d := x.h+x.k
    have hp : 0 < d := x.totalPos
    have hne : d ≠ 0 := by grind
    have hi := Rat.mul_inv_cancel d hne
    have hℓ : 0 ≤ d⁻¹ := (Lean.Grind.Field.IsOrdered.inv_nonneg_iff).2 (by grind)
    have hs0 : 0 ≤ (x.k-r*d)^2 := Lean.Grind.OrderedRing.sq_nonneg
    have hs := Rat.mul_nonneg hs0 hℓ
    have hsum := Rat.add_nonneg hs ih
    change 0 ≤ (x.k^2/d + slotM t) - 2*r*(x.k+slotK t) + r^2*(d+slotT t)
    rw [Rat.div_def]
    have he :
        (x.k-r*d)^2*d⁻¹ + (slotM t-2*r*slotK t+r^2*slotT t) =
          (x.k^2*d⁻¹+slotM t)-2*r*(x.k+slotK t)+r^2*(d+slotT t) := by
      grind
    rw [← he]
    exact hsum

private theorem slotTPositive (x : Slot) (xs : List Slot) :
    0 < slotT (x :: xs) := by
  induction xs generalizing x with
  | nil => simpa [slotT, Rat.add_zero] using x.totalPos
  | cons y ys ih =>
    have hx := x.totalPos
    have ht := ih y
    change 0 < x.h+x.k+slotT (y::ys)
    grind

private theorem slotCauchy (xs : List Slot) : slotK xs ^ 2 ≤ slotT xs * slotM xs := by
  cases xs with
  | nil => simp only [slotK, slotT, slotM]; grind
  | cons x t =>
    let xs := x :: t
    change slotK xs ^ 2 ≤ slotT xs * slotM xs
    have hp := slotTPositive x t
    have hne : slotT xs ≠ 0 := by grind
    have hn : 0 ≤ slotT xs := by grind
    let r := slotK xs / slotT xs
    have hcan : r * slotT xs = slotK xs := by
      dsimp [r]
      rw [Rat.div_def]
      have hi := Rat.mul_inv_cancel _ hne
      grind
    have hh := Rat.mul_nonneg hn (slotCauchySOS xs r)
    have heq :
      slotT xs*(slotM xs-2*r*slotK xs+r^2*slotT xs)
        = slotT xs*slotM xs-slotK xs^2 := by
      grind
    rw [heq] at hh
    exact (Rat.le_iff_sub_nonneg _ _).mpr hh

private theorem slotDecomp (xs : List Slot) : slotK xs - slotM xs = slotF xs := by
  induction xs with
  | nil => grind [slotK, slotM, slotF]
  | cons x t ih =>
    let d := x.h+x.k
    have hp : 0 < d := x.totalPos
    have hne : d ≠ 0 := by grind
    have hi := Rat.mul_inv_cancel d hne
    change x.k + slotK t - (x.k^2/d + slotM t) = x.h*x.k/d + slotF t
    rw [Rat.div_def, Rat.div_def]
    grind

theorem finite_harmonic (xs : List Slot) :
    slotF xs * slotT xs ≤ slotK xs * (slotT xs - slotK xs) := by
  have h₁ := slotCauchy xs
  have h₂ := slotDecomp xs
  rw [← h₂]
  apply (Rat.le_iff_sub_nonneg _ _).mpr
  have he :
      slotK xs*(slotT xs-slotK xs) - (slotK xs-slotM xs)*slotT xs =
        slotT xs*slotM xs-slotK xs^2 := by grind
  rw [he]
  exact (Rat.le_iff_sub_nonneg _ _).mp h₁

def slotH : List Slot → Rat
  | [] => 0
  | x :: t => x.h + slotH t

private theorem slotT_sum (xs : List Slot) : slotT xs = slotK xs + slotH xs := by
  induction xs with
  | nil => simp only [slotT, slotK, slotH]; grind
  | cons x t ih =>
    simp only [slotT, slotK, slotH]
    rw [ih]
    grind

theorem finite_harmonic_ratio (xs : List Slot) :
    slotF xs ≤ slotK xs*slotH xs/(slotK xs+slotH xs) := by
  cases xs with
  | nil => simp only [slotF, slotK, slotH]; grind
  | cons x t =>
    let xs := x :: t
    change slotF xs ≤ slotK xs*slotH xs/(slotK xs+slotH xs)
    rw [← slotT_sum xs, Rat.div_def]
    apply (Lean.Grind.Field.IsOrdered.le_mul_inv_iff_mul_le _ _ (slotTPositive x t)).2
    have h := finite_harmonic xs
    have he : slotT xs-slotK xs = slotH xs := by rw [slotT_sum]; grind
    rw [he] at h
    exact h

#print axioms finite_harmonic
#print axioms finite_harmonic_ratio

end FiniteSums

end HypercubeStabilityCore
