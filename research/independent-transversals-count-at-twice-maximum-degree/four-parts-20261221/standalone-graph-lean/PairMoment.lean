import Average
open FiniteAvg

namespace PairMoment

def A2 (m : Nat) (f : Nat → Nat → Rat) : Rat := A m (fun x => A m (f x))
def row (m : Nat) (f : Nat → Nat → Rat) (x : Nat) : Rat := A m (f x)
def col (m : Nat) (f : Nat → Nat → Rat) (y : Nat) : Rat := A m (fun x => f x y)

theorem pair_congr {m : Nat} {f g : Nat → Nat → Rat}
    (h : ∀ x < m, ∀ y < m, f x y = g x y) : A2 m f = A2 m g := by
  apply avg_congr
  exact fun x hx => avg_congr (h x hx)

theorem pair_add (m : Nat) (f g : Nat → Nat → Rat) :
    A2 m (fun x y => f x y + g x y) = A2 m f + A2 m g := by
  simp only [A2, avg_add]

theorem pair_scale (m : Nat) (c : Rat) (f : Nat → Nat → Rat) :
    A2 m (fun x y => c * f x y) = c * A2 m f := by
  simp only [A2, avg_scale]

theorem pair_sub (m : Nat) (f g : Nat → Nat → Rat) :
    A2 m (fun x y => f x y - g x y) = A2 m f - A2 m g := by
  simp only [A2, avg_sub]

theorem pair_mono {m : Nat} {f g : Nat → Nat → Rat}
    (h : ∀ x < m, ∀ y < m, f x y ≤ g x y) : A2 m f ≤ A2 m g := by
  exact avg_mono (fun x hx => avg_mono (h x hx))

theorem pair_swap (m : Nat) (f : Nat → Nat → Rat) :
    A2 m f = A2 m (fun x y => f y x) := avg_swap m m f

theorem col_mean (m : Nat) (f : Nat → Nat → Rat) : A m (col m f) = A2 m f :=
  (pair_swap m f).symm

theorem row_mean (m : Nat) (f : Nat → Nat → Rat) : A m (row m f) = A2 m f := rfl

theorem pair_prod (m : Nat) (r s : Nat → Rat) :
    A2 m (fun x y => r x * s y) = A m r * A m s := by
  simp only [A2, avg_scale, avg_const_mul]

theorem pair_row (m : Nat) (f : Nat → Nat → Rat) (q : Nat → Rat) :
    A2 m (fun x y => f x y * q x) = A m (fun x => row m f x * q x) := by
  simp only [A2, row, avg_const_mul]

theorem pair_col (m : Nat) (f : Nat → Nat → Rat) (q : Nat → Rat) :
    A2 m (fun x y => f x y * q y) = A m (fun y => col m f y * q y) := by
  rw [pair_swap, pair_row]
  rfl

def E (m : Nat) (f : Nat → Nat → Rat) : Rat :=
  A2 m f/2 + 2*A2 m f*A2 m f
    - A m (fun x => row m f x * row m f x) - A m (fun y => col m f y * col m f y)

theorem secondMoment (m : Nat) (f : Nat → Nat → Rat) :
    E m f = 2 * A2 m (fun x y =>
      f x y * (1/2-row m f x) * (1/2-col m f y) +
      (1-f x y) * row m f x * col m f y) := by
  rw [pair_congr (g := fun x y =>
    (1/4)*f x y - (1/2)*(f x y*row m f x) - (1/2)*(f x y*col m f y) +
       row m f x*col m f y) (fun x _ y _ => by grind)]
  rw [pair_add, pair_sub, pair_sub, pair_scale, pair_scale, pair_scale,
      pair_row, pair_col, pair_prod, row_mean, col_mean]
  unfold E
  grind

theorem pair_defect (m : Nat) (f : Nat → Nat → Rat) (u v : Nat → Rat)
    (hb : ∀ x < m, ∀ y < m, 0 ≤ f x y ∧ f x y ≤ 1)
    (hr : ∀ x < m, row m f x + u x ≤ 1/2)
    (hs : ∀ y < m, col m f y + v y ≤ 1/2)
    (hu : ∀ x < m, 0 ≤ u x) (hv : ∀ y < m, 0 ≤ v y) :
    A2 m (fun x y => f x y *
      (u x * (1/2-col m f y) + v y * (1/2-row m f x))) ≤ E m f := by
  rw [secondMoment]
  rw [← pair_scale]
  apply pair_mono
  intro x hx y hy
  have fp := hb x hx y hy
  have rp : 0 ≤ row m f x := avg_nonneg (fun j hj => (hb x hx j hj).1)
  have cp : 0 ≤ col m f y := avg_nonneg (fun i hi => (hb i hi y hy).1)
  have rb := hr x hx
  have cb := hs y hy
  have H1 : 0 ≤ f x y * (1/2 - row m f x - u x) * (1/2 - col m f y) :=
    Rat.mul_nonneg (Rat.mul_nonneg fp.1 (by grind)) (by have := hv y hy; grind)
  have H2 : 0 ≤ f x y * (1/2 - col m f y - v y) * (1/2 - row m f x) :=
    Rat.mul_nonneg (Rat.mul_nonneg fp.1 (by grind)) (by have := hu x hx; grind)
  have H3 : 0 ≤ (1-f x y) * row m f x*col m f y :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind) rp) cp
  grind

theorem pair_rearrange (m : Nat) (f : Nat → Nat → Rat) (u v : Nat → Rat) :
    A2 m (fun x y => f x y *
       (u x * (1/2-col m f y) + v y * (1/2-row m f x))) =
      (A m (fun x => row m f x*u x) + A m (fun y => col m f y*v y))/2
      - A2 m (fun x y => f x y*u x*col m f y)
      - A2 m (fun x y => f x y*v y*row m f x) := by
  rw [pair_congr (g := fun x y => (1/2) * (f x y*u x) +
        (1/2)*(f x y*v y) - f x y*u x*col m f y - f x y*v y*row m f x)
      (fun x _ y _ => by grind)]
  rw [pair_sub, pair_sub, pair_add, pair_scale, pair_scale, pair_row, pair_col]
  grind

#print axioms PairMoment.pair_defect
#print axioms PairMoment.pair_rearrange
end PairMoment
