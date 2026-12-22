import Lean
namespace PeakRecovery
set_option maxHeartbeats 1500000

def sq (x : Rat) := x*x

theorem sq_nonneg (x : Rat) : 0 ≤ sq x := by
  unfold sq
  rcases (Rat.le_total : (0 : Rat) ≤ x ∨ x ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by simpa using Rat.neg_le_neg h
    have hh := Rat.mul_nonneg h' h'
    have he : (-x)*(-x) = x*x := by grind
    simpa [he] using hh

theorem unit_sq_le (c : Rat) (hl : -1 ≤ c) (hh : c ≤ 1) : sq c ≤ 1 := by
  have h1 : 0 ≤ 1-c := by grind
  have h2 : 0 ≤ 1+c := by grind
  have hh := Rat.mul_nonneg h1 h2
  unfold sq
  grind

theorem square_magnitude_forward (a b : Rat) (hb : 0 ≤ b) (h : b ≤ a) :
    sq (a-b) ≤ sq a-sq b := by
  have h1 : 0 ≤ a-b := by grind
  have h2 := Rat.mul_nonneg hb h1
  unfold sq
  grind

theorem square_magnitude_reverse (a b : Rat) (ha : 0 ≤ a) (h : a ≤ b) :
    sq (a-b) ≤ sq b-sq a := by
  have h1 : 0 ≤ b-a := by grind
  have h2 := Rat.mul_nonneg ha h1
  unfold sq
  grind

def lost (w c : Rat) := w*(1-sq c)

def bad (c : Rat) : Rat := if c = 1 ∨ c = -1 then 0 else 1

theorem lost_nonneg (w c : Rat) (hw : 0 ≤ w) (hl : -1 ≤ c) (hh : c ≤ 1) :
    0 ≤ lost w c := by
  have h := unit_sq_le c hl hh
  have h' : 0 ≤ 1-sq c := by grind
  exact Rat.mul_nonneg hw h'

theorem lost_cap (w c cap : Rat) (hw : 0 ≤ w) (hcap : w ≤ cap) :
    lost w c ≤ cap * bad c := by
  unfold bad
  split
  · rename_i h
    rcases h with h | h
    · rw [h]
      unfold lost sq
      grind
    · rw [h]
      unfold lost sq
      grind
  · have h := Rat.mul_nonneg hw (sq_nonneg c)
    unfold lost
    grind

def energy (xs : List (Rat × Rat)) : Rat :=
  (xs.map fun p => p.1).sum

def kept (xs : List (Rat × Rat)) : Rat :=
  (xs.map fun (w,c) => w*sq c).sum

def badCount (xs : List (Rat × Rat)) : Rat :=
  (xs.map fun p => bad p.2).sum

theorem energy_loss (xs : List (Rat × Rat)) :
    energy xs - kept xs = (xs.map fun (w,c) => lost w c).sum := by
  induction xs with
  | nil => simp [energy, kept] <;> grind
  | cons p xs ih =>
    cases p with
    | mk w c =>
      change w + energy xs - (w*sq c + kept xs) =
        lost w c + (xs.map fun (w,c) => lost w c).sum
      rw [← ih]
      unfold lost
      grind

theorem one_sided_cube_loss (xs : List (Rat × Rat)) (cap : Rat)
    (hw : ∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 ≤ cap) :
    energy xs - cap*badCount xs ≤ kept xs := by
  induction xs with
  | nil => simp [energy, badCount, kept] <;> grind
  | cons p xs ih =>
    cases p with
    | mk w c =>
      have h := hw (w,c) (by simp)
      have htail : ∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 ≤ cap := by
        intro q hq
        exact hw q (List.mem_cons_of_mem _ hq)
      have ht := ih htail
      have hl := lost_cap w c cap h.1 h.2
      unfold lost at hl
      change w + energy xs - cap*(bad c + badCount xs) ≤ w*sq c + kept xs
      grind

theorem kept_at_most_total (xs : List (Rat × Rat))
    (hw : ∀ p ∈ xs, 0 ≤ p.1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) :
    kept xs ≤ energy xs := by
  induction xs with
  | nil => simp [energy, kept]
  | cons p xs ih =>
    cases p with
    | mk w c =>
      have h := hw (w,c) (by simp)
      have ht := ih (by
        intro q hq
        exact hw q (List.mem_cons_of_mem _ hq))
      have hl := lost_nonneg w c h.1 h.2.1 h.2.2
      unfold lost at hl
      change w*sq c + kept xs ≤ w + energy xs
      grind

theorem fractional_column_budget (xs : List (Rat × Rat)) (cap budget : Rat)
    (hc : 0 ≤ cap) (hb : badCount xs ≤ budget)
    (hw : ∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 ≤ cap) :
    energy xs-cap*budget ≤ kept xs := by
  have ht := one_sided_cube_loss xs cap hw
  have hh := Rat.mul_le_mul_of_nonneg_left hb hc
  grind

theorem interval_ramp_integrals (epsilon : Rat) :
    (1-2*epsilon)+2*(epsilon/3)=1-4*epsilon/3 ∧
    2*(epsilon - 2*(epsilon/2) + epsilon/3)= 2*epsilon/3 := by
  constructor <;> grind

theorem reflected_lobe_moments (e m : Rat) :
    e-e-e+e = 0 ∧
    m-(m+e/4)-(m+e/2)+(m+3*e/4) = 0 := by
  constructor <;> grind

def coordSq (xs : List Rat) : Rat := (xs.map sq).sum

def outerSq (xs ys : List Rat) : Rat :=
  (xs.map fun x => (ys.map fun y => sq (x*y)).sum).sum

theorem sq_prod (x y : Rat) : sq (x*y) = sq x*sq y := by
  unfold sq
  grind

theorem rowSq (x : Rat) (ys : List Rat) :
    (ys.map fun y => sq (x*y)).sum = sq x*coordSq ys := by
  induction ys with
  | nil => simp [coordSq]
  | cons y ys ih =>
    change sq (x*y) + (ys.map fun y => sq (x*y)).sum
      = sq x*(sq y+coordSq ys)
    rw [ih, sq_prod]
    grind

theorem matrixSq (xs ys : List Rat) :
    outerSq xs ys = coordSq xs * coordSq ys := by
  induction xs with
  | nil => simp [outerSq, coordSq]
  | cons x xs ih =>
    change (ys.map fun y => sq (x*y)).sum + outerSq xs ys =
      (sq x+coordSq xs)*coordSq ys
    rw [ih, rowSq]
    grind

theorem unit_rank_one_energy (theta : List Rat) (h : coordSq theta = 1) :
    outerSq theta theta = 1 := by
  rw [matrixSq, h]
  grind

theorem two_cell_variance (w a b : Rat) :
    w*sq a+(1-w)*sq b - sq (w*a+(1-w)*b)
      = w*(1-w)*sq (a-b) := by
  unfold sq
  grind

theorem two_cell_jensen (w a b : Rat) (hl : 0 ≤ w) (hh : w ≤ 1) :
    sq (w*a+(1-w)*b) ≤ w*sq a+(1-w)*sq b := by
  have hy : 0 ≤ 1-w := by grind
  have hz := Rat.mul_nonneg (Rat.mul_nonneg hl hy) (sq_nonneg (a-b))
  have h := two_cell_variance w a b
  grind

def lineRow (xs : List (Rat × Rat × Rat)) (t : Rat) : Rat :=
  (xs.map fun (a,c,v) => a*(c+t*v)).sum

def directionRow (xs : List (Rat × Rat × Rat)) : Rat :=
  (xs.map fun (a,_,v) => a*v).sum

theorem line_row_distrib (xs : List (Rat × Rat × Rat)) (t : Rat) :
    lineRow xs t = lineRow xs 0 + t*directionRow xs := by
  induction xs with
  | nil => simp [lineRow, directionRow] <;> grind
  | cons p xs ih =>
    rcases p with ⟨a,c,v⟩
    change a*(c+t*v) + lineRow xs t =
      a*(c+0*v) + lineRow xs 0 + t*(a*v+directionRow xs)
    rw [ih]
    grind

theorem row_kernel_preserve (xs : List (Rat × Rat × Rat)) (t : Rat)
    (h : directionRow xs = 0) : lineRow xs t = lineRow xs 0 := by
  rw [line_row_distrib, h]
  grind

def energyStep (xs : List (Rat × Rat)) (t : Rat) : Rat :=
  (xs.map fun (c,v) => sq (c+t*v)).sum

def dirSquare (xs : List (Rat × Rat)) : Rat :=
  (xs.map fun p => sq p.2).sum

theorem symmetric_gain (xs : List (Rat × Rat)) (t : Rat) :
    energyStep xs t + energyStep xs (-t) =
      2*energyStep xs 0 + 2*sq t*dirSquare xs := by
  induction xs with
  | nil => simp [energyStep, dirSquare]
  | cons p xs ih =>
    rcases p with ⟨c,v⟩
    change sq (c+t*v)+energyStep xs t + (sq (c+(-t)*v)+energyStep xs (-t)) =
        2*(sq (c+0*v)+energyStep xs 0) + 2*sq t*(sq v+dirSquare xs)
    unfold sq at *
    grind

#print axioms sq_nonneg
#print axioms unit_sq_le
#print axioms square_magnitude_forward
#print axioms square_magnitude_reverse
#print axioms lost_nonneg
#print axioms lost_cap
#print axioms energy_loss
#print axioms one_sided_cube_loss
#print axioms kept_at_most_total
#print axioms fractional_column_budget
#print axioms interval_ramp_integrals
#print axioms reflected_lobe_moments
#print axioms line_row_distrib
#print axioms row_kernel_preserve
#print axioms symmetric_gain
#print axioms sq_prod
#print axioms rowSq
#print axioms matrixSq
#print axioms unit_rank_one_energy
#print axioms two_cell_variance
#print axioms two_cell_jensen
end PeakRecovery
