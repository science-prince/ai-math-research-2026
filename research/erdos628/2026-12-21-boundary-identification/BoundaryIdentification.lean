import Std

namespace BoundaryIdentification

theorem multiClasses_le_excess {t d m : Nat} (h : d + m ≤ t) :
    m ≤ t - d := by omega

/-- If the separator is too colorful, its singleton-label part forces
enough colors to agree with the coloring on the other side. -/
theorem colorful_boundary {t a d m s c : Nat}
    (hsize : d + m ≤ t) (hχ : c ≤ m + s) (hbad : t + 1 ≤ c + a) :
    d + 1 ≤ s + a := by omega

theorem one_singleton {t a singleton multi : Nat}
    (ha : 3 ≤ a) (ht : t ≤ a + 1) (hc : singleton + multi = a)
    (hs : singleton + 2 * multi ≤ t) : 0 < singleton := by omega

theorem spare_colors {d keep a k r : Nat} (h : d + 1 ≤ keep + a)
    (hkd : keep ≤ d) (hkr : r + a = k) : r + (d - keep) < k := by omega

theorem no_all_neighbors_fit {r t inside : Nat} (ht : t ≤ r)
    (hm : inside + 1 ≤ t) : inside < r := by omega

theorem separate_order_and_color {a b k omegaA omegaZ chiA : Nat}
    (ha : 3 ≤ a) (hk : a + b = k + 1) (hA : omegaA < b)
    (hZ : omegaZ ≤ omegaA + 1) (hc : k ≤ chiA + 1) :
    omegaZ < k ∧ b ≤ chiA := by omega

theorem same_parameter_smaller {i t n : Nat} (ht : 2 ≤ t)
    (h : i + t ≤ n) : i + 1 < n := by omega

theorem exact_size_accounting {n z y i j t : Nat}
    (hn : n = i + j + t) (hz : z = i + 1) (hy : y = j + t) :
    n + 1 = z + y := by omega

theorem boundary_order_threshold {n z y : Nat}
    (hcount : n + 1 = z + y) (hz : 27 ≤ z) (hy : 22 + 3 ≤ y) :
    51 ≤ n := by omega

end BoundaryIdentification

#print axioms BoundaryIdentification.multiClasses_le_excess
#print axioms BoundaryIdentification.colorful_boundary
#print axioms BoundaryIdentification.one_singleton
#print axioms BoundaryIdentification.spare_colors
#print axioms BoundaryIdentification.no_all_neighbors_fit
#print axioms BoundaryIdentification.separate_order_and_color
#print axioms BoundaryIdentification.same_parameter_smaller
#print axioms BoundaryIdentification.exact_size_accounting
#print axioms BoundaryIdentification.boundary_order_threshold
