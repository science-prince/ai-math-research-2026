import Init

namespace DualSpine

theorem sparse_skip_lower {v e h x y s : Nat}
    (hx : x ≤ e) (hy : y ≤ h) (total : s + 2 * (x+y) = v+e+2*h) :
    v-e ≤ s := by omega

theorem dense_skip_lower {v e h x y s : Nat}
    (hx : x ≤ v) (hy : y ≤ h) (total : s + 2 * (x+y) = v+e+2*h) :
    e-v ≤ s := by omega

theorem dense_equality {v e h x y s : Nat}
    (hv : v ≤ e) (hx : x ≤ v) (hy : y ≤ h)
    (total : s + 2 * (x+y) = v+e+2*h) (eq : s = e-v) :
    x = v ∧ y = h := by omega

theorem sparse_equality {v e h x y s : Nat}
    (he : e ≤ v) (hx : x ≤ e) (hy : y ≤ h)
    (total : s + 2 * (x+y) = v+e+2*h) (eq : s = v-e) :
    x = e ∧ y = h := by omega

theorem dense_assignment_attains {v e h : Nat} (hv : v ≤ e) :
    (e-v)+2*(v+h) = v+e+2*h := by omega

theorem component_parity_rank {v e h s : Nat}
    (par : s+2*h = v+e) (odd : (v+e)%2=1) :
    s%2=1 := by omega

end DualSpine
#print axioms DualSpine.sparse_skip_lower
#print axioms DualSpine.dense_skip_lower
#print axioms DualSpine.dense_equality
#print axioms DualSpine.sparse_equality
#print axioms DualSpine.dense_assignment_attains
#print axioms DualSpine.component_parity_rank
