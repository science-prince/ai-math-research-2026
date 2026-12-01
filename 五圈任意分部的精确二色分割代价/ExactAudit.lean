import Proof

open SimpleGraph
open scoped Classical

/-- Read only the type of the open parent; do not use its proof value. -/
theorem parent_type_guard : (type_of% @_root_.Erdos23.erdos_23) =
    (∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        ∃ (H : SimpleGraph V),
          H ≤ G ∧ H.IsBipartite ∧
          (G.edgeFinset \ H.edgeFinset).card ≤ n^2) := by
  classical
  rfl

/-- Fully expanded independent target, with the canonical root name. -/
theorem exact_independent_target (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (∀ u v w x y : ℝ,
      0 ≤ u → u ≤ a → 0 ≤ v → v ≤ b → 0 ≤ w → w ≤ c →
      0 ≤ x → x ≤ d → 0 ≤ y → y ≤ e →
      min (a*b) (min (b*c) (min (c*d) (min (d*e) (e*a)))) ≤
        u*v + (a-u)*(b-v) + v*w + (b-v)*(c-w) +
        w*x + (c-w)*(d-x) + x*y + (d-x)*(e-y) + y*u + (e-y)*(a-u)) ∧
    (∃ u v w x y : ℝ,
      0 ≤ u ∧ u ≤ a ∧ 0 ≤ v ∧ v ≤ b ∧ 0 ≤ w ∧ w ≤ c ∧
      0 ≤ x ∧ x ≤ d ∧ 0 ≤ y ∧ y ≤ e ∧
        u*v + (a-u)*(b-v) + v*w + (b-v)*(c-w) +
        w*x + (c-w)*(d-x) + x*y + (d-x)*(e-y) + y*u + (e-y)*(a-u) =
      min (a*b) (min (b*c) (min (c*d) (min (d*e) (e*a))))) :=
  _root_.Erdos23.WeightedC5.minimum_monochromatic_cost a b c d e ha hb hc hd he

#print axioms Erdos23.WeightedC5.cost_lower
#print axioms Erdos23.WeightedC5.leastWeight_le_cost
#print axioms Erdos23.WeightedC5.endpoint_attainment
#print axioms Erdos23.WeightedC5.minimum_monochromatic_cost
#print axioms Erdos23.WeightedC5.natural_attainment
#print axioms exact_independent_target
#print axioms parent_type_guard
