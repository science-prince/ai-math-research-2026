import Product
import FourParts
open FiniteAvg PairMoment FourAverage

namespace Dense4

abbrev Mat := Nat → Nat → Bool
def bit (b : Bool) : Rat := if b then 1 else 0
theorem bit_bounds (b : Bool) : 0 ≤ bit b ∧ bit b ≤ 1 := by cases b <;> decide
def Mat.val (f : Mat) (x y : Nat) : Rat := bit (f x y)

structure Box where
  a : Mat
  b : Mat
  c : Mat
  d : Mat
  e : Mat
  f : Mat

def tr (f : Nat → Nat → Rat) (x y : Nat) : Rat := f y x
theorem row_tr (m : Nat) (f : Nat → Nat → Rat) : row m (tr f) = col m f := rfl
theorem col_tr (m : Nat) (f : Nat → Nat → Rat) : col m (tr f) = row m f := rfl
theorem row_nonneg (m : Nat) (f : Mat) (x : Nat) : 0 ≤ row m f.val x :=
  avg_nonneg (fun y _ => (bit_bounds (f x y)).1)
theorem col_nonneg (m : Nat) (f : Mat) (y : Nat) : 0 ≤ col m f.val y :=
  avg_nonneg (fun x _ => (bit_bounds (f x y)).1)
theorem mean_nonneg (m : Nat) (f : Mat) : 0 ≤ A2 m f.val :=
  avg_nonneg (fun x _ => row_nonneg m f x)

theorem point (a b c d e f : Bool) :
    4 * bit (!(a || b || c || d || e || f)) ≥
      4 - 4 * (bit a + bit b + bit c + bit d + bit e + bit f) + 4 * (bit a*bit f + bit b*bit e + bit c*bit d) +
      (bit a*bit b + bit a*bit c + bit b*bit c + bit a*bit d + bit a*bit e + bit d*bit e + bit b*bit d + bit b*bit f + bit d*bit f + bit c*bit e + bit c*bit f + bit e*bit f) + (bit a*bit b*(1-bit e-bit f) + bit a*bit c*(1-bit d-bit f) + bit b*bit c*(1-bit d-bit e) + bit a*bit d*(1-bit c-bit f) + bit a*bit e*(1-bit b-bit f) + bit d*bit e*(1-bit b-bit c) + bit b*bit d*(1-bit c-bit e) + bit b*bit f*(1-bit a-bit e) + bit d*bit f*(1-bit a-bit c) + bit c*bit e*(1-bit b-bit d) + bit c*bit f*(1-bit a-bit d) + bit e*bit f*(1-bit a-bit b)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [bit] <;> grind

theorem perm0123 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f x y z w) := by
  rfl
theorem perm0132 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f x y w z) := by
  calc
    A4 m f = A4 m (fun x y z w => f x y w z) := swap23 m (fun x y z w => f x y z w)
theorem perm0213 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f x z y w) := by
  calc
    A4 m f = A4 m (fun x y z w => f x z y w) := swap12 m (fun x y z w => f x y z w)
theorem perm0231 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f x z w y) := by
  calc
    A4 m f = A4 m (fun x y z w => f x y w z) := swap23 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f x z w y) := swap12 m (fun x y z w => f x y w z)
theorem perm0312 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f x w y z) := by
  calc
    A4 m f = A4 m (fun x y z w => f x z y w) := swap12 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f x w y z) := swap23 m (fun x y z w => f x z y w)
theorem perm0321 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f x w z y) := by
  calc
    A4 m f = A4 m (fun x y z w => f x z y w) := swap12 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f x w y z) := swap23 m (fun x y z w => f x z y w)
    _ = A4 m (fun x y z w => f x w z y) := swap12 m (fun x y z w => f x w y z)
theorem perm1023 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f y x z w) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
theorem perm1032 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f y x w z) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f y x w z) := swap23 m (fun x y z w => f y x z w)
theorem perm1203 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f y z x w) := by
  calc
    A4 m f = A4 m (fun x y z w => f x z y w) := swap12 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f y z x w) := swap01 m (fun x y z w => f x z y w)
theorem perm1230 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f y z w x) := by
  calc
    A4 m f = A4 m (fun x y z w => f x y w z) := swap23 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f x z w y) := swap12 m (fun x y z w => f x y w z)
    _ = A4 m (fun x y z w => f y z w x) := swap01 m (fun x y z w => f x z w y)
theorem perm1302 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f y w x z) := by
  calc
    A4 m f = A4 m (fun x y z w => f x z y w) := swap12 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f y z x w) := swap01 m (fun x y z w => f x z y w)
    _ = A4 m (fun x y z w => f y w x z) := swap23 m (fun x y z w => f y z x w)
theorem perm1320 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f y w z x) := by
  calc
    A4 m f = A4 m (fun x y z w => f x z y w) := swap12 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f x w y z) := swap23 m (fun x y z w => f x z y w)
    _ = A4 m (fun x y z w => f x w z y) := swap12 m (fun x y z w => f x w y z)
    _ = A4 m (fun x y z w => f y w z x) := swap01 m (fun x y z w => f x w z y)
theorem perm2013 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f z x y w) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f z x y w) := swap12 m (fun x y z w => f y x z w)
theorem perm2031 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f z x w y) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f y x w z) := swap23 m (fun x y z w => f y x z w)
    _ = A4 m (fun x y z w => f z x w y) := swap12 m (fun x y z w => f y x w z)
theorem perm2103 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f z y x w) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f z x y w) := swap12 m (fun x y z w => f y x z w)
    _ = A4 m (fun x y z w => f z y x w) := swap01 m (fun x y z w => f z x y w)
theorem perm2130 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f z y w x) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f y x w z) := swap23 m (fun x y z w => f y x z w)
    _ = A4 m (fun x y z w => f z x w y) := swap12 m (fun x y z w => f y x w z)
    _ = A4 m (fun x y z w => f z y w x) := swap01 m (fun x y z w => f z x w y)
theorem perm2301 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f z w x y) := by
  calc
    A4 m f = A4 m (fun x y z w => f x z y w) := swap12 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f y z x w) := swap01 m (fun x y z w => f x z y w)
    _ = A4 m (fun x y z w => f y w x z) := swap23 m (fun x y z w => f y z x w)
    _ = A4 m (fun x y z w => f z w x y) := swap12 m (fun x y z w => f y w x z)
theorem perm2310 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f z w y x) := by
  calc
    A4 m f = A4 m (fun x y z w => f x z y w) := swap12 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f y z x w) := swap01 m (fun x y z w => f x z y w)
    _ = A4 m (fun x y z w => f y w x z) := swap23 m (fun x y z w => f y z x w)
    _ = A4 m (fun x y z w => f z w x y) := swap12 m (fun x y z w => f y w x z)
    _ = A4 m (fun x y z w => f z w y x) := swap01 m (fun x y z w => f z w x y)
theorem perm3012 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f w x y z) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f z x y w) := swap12 m (fun x y z w => f y x z w)
    _ = A4 m (fun x y z w => f w x y z) := swap23 m (fun x y z w => f z x y w)
theorem perm3021 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f w x z y) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f z x y w) := swap12 m (fun x y z w => f y x z w)
    _ = A4 m (fun x y z w => f w x y z) := swap23 m (fun x y z w => f z x y w)
    _ = A4 m (fun x y z w => f w x z y) := swap12 m (fun x y z w => f w x y z)
theorem perm3102 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f w y x z) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f z x y w) := swap12 m (fun x y z w => f y x z w)
    _ = A4 m (fun x y z w => f z y x w) := swap01 m (fun x y z w => f z x y w)
    _ = A4 m (fun x y z w => f w y x z) := swap23 m (fun x y z w => f z y x w)
theorem perm3120 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f w y z x) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f z x y w) := swap12 m (fun x y z w => f y x z w)
    _ = A4 m (fun x y z w => f w x y z) := swap23 m (fun x y z w => f z x y w)
    _ = A4 m (fun x y z w => f w x z y) := swap12 m (fun x y z w => f w x y z)
    _ = A4 m (fun x y z w => f w y z x) := swap01 m (fun x y z w => f w x z y)
theorem perm3201 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f w z x y) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f z x y w) := swap12 m (fun x y z w => f y x z w)
    _ = A4 m (fun x y z w => f z y x w) := swap01 m (fun x y z w => f z x y w)
    _ = A4 m (fun x y z w => f w y x z) := swap23 m (fun x y z w => f z y x w)
    _ = A4 m (fun x y z w => f w z x y) := swap12 m (fun x y z w => f w y x z)
theorem perm3210 (m : Nat) (f : F4) :
    A4 m f = A4 m (fun x y z w => f w z y x) := by
  calc
    A4 m f = A4 m (fun x y z w => f y x z w) := swap01 m (fun x y z w => f x y z w)
    _ = A4 m (fun x y z w => f z x y w) := swap12 m (fun x y z w => f y x z w)
    _ = A4 m (fun x y z w => f z y x w) := swap01 m (fun x y z w => f z x y w)
    _ = A4 m (fun x y z w => f w y x z) := swap23 m (fun x y z w => f z y x w)
    _ = A4 m (fun x y z w => f w z x y) := swap12 m (fun x y z w => f w y x z)
    _ = A4 m (fun x y z w => f w z y x) := swap01 m (fun x y z w => f w z x y)
end Dense4
