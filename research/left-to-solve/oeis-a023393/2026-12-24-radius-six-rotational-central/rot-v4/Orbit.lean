import Lean

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
namespace OrbitPacking

open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

def norm2 (x y : R) : R := x*x+y*y

theorem average_rotated_pair (x y c d : R) :
    norm2 (c+x) (d+y) + norm2 (c-x) (d-y) =
      2*(norm2 x y + norm2 c d) := by
  unfold norm2
  grind

theorem opposite_cross (x y u v : R) :
    norm2 (x+u) (y+v) + norm2 (x-u) (y-v) =
      2*(norm2 x y + norm2 u v) := by
  unfold norm2
  grind

theorem inner_product_fold (x y u v : R) :
    norm2 (x+u) (y+v) - norm2 (x-u) (y-v) = 4*(x*u+y*v) := by
  unfold norm2
  grind

theorem reflected_axis_distance (x y a : R) :
    norm2 (-x-a) (-y) = norm2 (x-(-a)) y := by
  unfold norm2
  grind

theorem mirror_shift_average (x y d : R) :
    norm2 x (y-d) + norm2 x (-y-d) = 2*(norm2 x y+d*d) := by
  unfold norm2
  grind

theorem refl_cross_safe (x y u v : R) (hy : 1≤y) (hv : 1≤v) :
    4≤norm2 (x+u) (y+v) := by
  have ht : 0≤y+v-2 := by grind
  have hs : 0≤y+v+2 := by grind
  have h0 := OrderedRing.mul_nonneg ht hs
  have hz : 0≤(x+u)*(x+u) := by
    by_cases h : 0≤x+u
    · exact OrderedRing.mul_nonneg h h
    · have p : 0≤-(x+u) := by grind
      have q := OrderedRing.mul_nonneg p p
      grind
  unfold norm2
  grind

theorem pair_orbit_radius (x y : R) (h : 4 ≤ norm2 (x+x) (y+y)) :
    1 ≤ norm2 x y := by
  unfold norm2 at *
  have z : (x+x)*(x+x)+(y+y)*(y+y) = 4*(x*x+y*y) := by grind
  grind

theorem convex_radius_product (x y : R) (h : 0≤(x-y)*(x-y)) :
    2*x*y ≤ x*x+y*y := by grind

theorem cap_category_count (q m n s : Nat) (h : n = q*m+s)
    (hN : n≤15) : q*m≤15 := by omega

theorem fixed_axis_count (a b : Int) (n : Nat)
    (hal : (-5:Int)≤a) (hbu : b≤5) (hg : a+2*((n:Int)-1)≤b) :
    n≤6 := by omega

theorem six_axis_endpoints (a b : Int) (hal : (-5:Int)≤a) (hbu : b≤5)
    (hg : a+10≤b) : a = -5 ∧ b=5 := by omega

theorem diameter_counts (upper lower strip : Nat)
    (h1 : upper≤13) (h2 : lower≤13) (hn : upper+lower+strip=28) : 2≤strip := by omega

theorem no_bipartition_sizes (left right : Nat)
    (hn : 27≤left+right) (hl : left≤13) (hr : right≤13) : False := by omega

#print axioms OrbitPacking.average_rotated_pair
#print axioms OrbitPacking.opposite_cross
#print axioms OrbitPacking.inner_product_fold
#print axioms OrbitPacking.reflected_axis_distance
#print axioms OrbitPacking.mirror_shift_average
#print axioms OrbitPacking.refl_cross_safe
#print axioms OrbitPacking.pair_orbit_radius
#print axioms OrbitPacking.convex_radius_product
#print axioms OrbitPacking.cap_category_count
#print axioms OrbitPacking.fixed_axis_count
#print axioms OrbitPacking.six_axis_endpoints
#print axioms OrbitPacking.diameter_counts
#print axioms OrbitPacking.no_bipartition_sizes
end OrbitPacking

