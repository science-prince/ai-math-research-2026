import Mathlib

/-!
# The eight-vertex Möbius ladder: a sharp near-bipartite boundary

The vertices are `Fin 8`. The twelve unordered edges are the edges of `C8`
together with the four pairs of opposite vertices. Every Bool vertex coloring
has at least two distinct monochromatic unordered edges, and deleting at most
one edge cannot make this graph bipartite. Both bounds are attained by the
explicit coloring and two-edge deletion below.

This certificate only shows that a seven-vertex near-bipartite threshold cannot
be extended to eight vertices. It makes no claim about a counterexample to
Erdős 151 or about failure of adaptive colorability.
-/

namespace Erdos151Eight

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Eight cycle edges, followed by the four opposite-vertex edges. -/
def edgeTable : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 6), s(6, 7), s(0, 7),
   s(0, 4), s(1, 5), s(2, 6), s(3, 7)}

/-- The explicitly specified Möbius ladder on eight vertices. -/
def graph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet (edgeTable : Set (Sym2 (Fin 8)))

instance : DecidableRel graph.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromEdgeSet (edgeTable : Set (Sym2 (Fin 8)))).Adj)

/-- The edge table is exactly `C8` with a neighbor at distance four. -/
theorem graph_adj_iff :
    ∀ u v : Fin 8, graph.Adj u v ↔
      (u.val + 1) % 8 = v.val ∨ (v.val + 1) % 8 = u.val ∨
        (u.val + 4) % 8 = v.val := by
  decide +kernel

private theorem edgeTable_spec :
    ∀ u v : Fin 8, s(u, v) ∈ edgeTable ↔ graph.Adj u v := by
  decide +kernel

/-- Every listed edge is an actual graph edge, with no loops or duplicates. -/
theorem edgeFinset_eq : graph.edgeFinset = edgeTable := by
  ext e
  obtain ⟨u, v⟩ := e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact (edgeTable_spec u v).symm

theorem graph_has_twelve_edges : graph.edgeFinset.card = 12 := by
  rw [edgeFinset_eq]
  decide +kernel

private theorem no_triangle :
    ∀ u v w : Fin 8, ¬(graph.Adj u v ∧ graph.Adj u w ∧ graph.Adj v w) := by
  decide +kernel

/-- Triangle-freeness in the standard Mathlib predicate. -/
theorem graph_cliqueFree_three : graph.CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact no_triangle u v w ⟨huv, huw, hvw⟩

/-- An unordered edge is monochromatic iff its image is a diagonal Bool pair. -/
def monochromatic (c : Fin 8 → Bool) (e : Sym2 (Fin 8)) : Prop :=
  (e.map c).IsDiag

instance (c : Fin 8 → Bool) : DecidablePred (monochromatic c) :=
  fun e => inferInstanceAs (Decidable ((e.map c).IsDiag))

@[simp] theorem monochromatic_mk (c : Fin 8 → Bool) (u v : Fin 8) :
    monochromatic c s(u, v) ↔ c u = c v := by
  rfl

private theorem bit_pattern_lower_bound :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      2 ≤ (edgeTable.filter
        (monochromatic ![b0, b1, b2, b3, b4, b5, b6, b7])).card := by
  decide +kernel

/-- The universal bound counts actual unordered edges of the `SimpleGraph`. -/
theorem every_bool_coloring_at_least_two (c : Fin 8 → Bool) :
    2 ≤ (graph.edgeFinset.filter (monochromatic c)).card := by
  have h : ![c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7] = c := by
    funext v
    fin_cases v <;> rfl
  rw [edgeFinset_eq]
  simpa only [h] using
    bit_pattern_lower_bound (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)

/-- Two distinct unordered edges, with the color equalities stated at endpoints. -/
theorem every_bool_coloring_two_monochromatic_edges (c : Fin 8 → Bool) :
    ∃ u v x y : Fin 8,
      graph.Adj u v ∧ graph.Adj x y ∧ s(u, v) ≠ s(x, y) ∧
        c u = c v ∧ c x = c y := by
  have hcard : 1 < (graph.edgeFinset.filter (monochromatic c)).card :=
    lt_of_lt_of_le (by decide : 1 < 2) (every_bool_coloring_at_least_two c)
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨u, v⟩ := e
  obtain ⟨x, y⟩ := f
  obtain ⟨heG, heC⟩ := Finset.mem_filter.mp he
  obtain ⟨hfG, hfC⟩ := Finset.mem_filter.mp hf
  refine ⟨u, v, x, y, ?_, ?_, hef, ?_, ?_⟩
  · exact (SimpleGraph.mem_edgeSet graph).mp (SimpleGraph.mem_edgeFinset.mp heG)
  · exact (SimpleGraph.mem_edgeSet graph).mp (SimpleGraph.mem_edgeFinset.mp hfG)
  · exact (monochromatic_mk c u v).mp heC
  · exact (monochromatic_mk c x y).mp hfC

private theorem fin_two_bool_reflects_equality :
    ∀ i j : Fin 2, decide (i = 1) = decide (j = 1) → i = j := by
  decide +kernel

/-- This also permits a deletion set containing nonedges; at most one pair is removed. -/
theorem delete_at_most_one_not_bipartite (deleted : Finset (Sym2 (Fin 8)))
    (hcard : deleted.card ≤ 1) :
    ¬(graph.deleteEdges (deleted : Set (Sym2 (Fin 8)))).IsBipartite := by
  intro hb
  obtain ⟨color⟩ := hb
  let c : Fin 8 → Bool := fun v => decide (color v = 1)
  obtain ⟨u, v, x, y, huv, hxy, hdist, hcu, hcx⟩ :=
    every_bool_coloring_two_monochromatic_edges c
  have he : s(u, v) ∈ deleted := by
    by_contra hnot
    have hadj : (graph.deleteEdges (deleted : Set (Sym2 (Fin 8)))).Adj u v :=
      SimpleGraph.deleteEdges_adj.mpr ⟨huv, hnot⟩
    exact color.valid hadj (fin_two_bool_reflects_equality (color u) (color v) hcu)
  have hf : s(x, y) ∈ deleted := by
    by_contra hnot
    have hadj : (graph.deleteEdges (deleted : Set (Sym2 (Fin 8)))).Adj x y :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hnot⟩
    exact color.valid hadj (fin_two_bool_reflects_equality (color x) (color y) hcx)
  exact hdist ((Finset.card_le_one.mp hcard) s(u, v) he s(x, y) hf)

/-- The coloring attains two monochromatic edges: `{0,7}` and `{3,4}`. -/
def tightColor : Fin 8 → Bool :=
  ![false, true, false, true, true, false, true, false]

def tightDeletion : Finset (Sym2 (Fin 8)) := {s(0, 7), s(3, 4)}

theorem tightColor_monochromatic_edges :
    graph.edgeFinset.filter (monochromatic tightColor) = tightDeletion := by
  rw [edgeFinset_eq]
  decide +kernel

theorem tightColor_has_exactly_two :
    (graph.edgeFinset.filter (monochromatic tightColor)).card = 2 := by
  rw [tightColor_monochromatic_edges]
  decide +kernel

private def tightFinColor : Fin 8 → Fin 2 :=
  fun v => if tightColor v then 1 else 0

private theorem tightFinColor_valid :
    ∀ u v : Fin 8,
      (graph.deleteEdges (tightDeletion : Set (Sym2 (Fin 8)))).Adj u v →
        tightFinColor u ≠ tightFinColor v := by
  decide +kernel

/-- The two-edge deletion bound is attained in Mathlib's bipartite predicate. -/
theorem delete_two_is_bipartite :
    tightDeletion.card = 2 ∧
      (graph.deleteEdges (tightDeletion : Set (Sym2 (Fin 8)))).IsBipartite := by
  refine ⟨?_, ?_⟩
  · decide +kernel
  · exact ⟨SimpleGraph.Coloring.mk tightFinColor
      (fun {u v} huv => tightFinColor_valid u v huv)⟩

/-- The boundary certificate, without any assertion about adaptive colorability. -/
theorem sharp_boundary_certificate :
    Fintype.card (Fin 8) = 8 ∧ graph.edgeFinset.card = 12 ∧ graph.CliqueFree 3 ∧
      (∀ c : Fin 8 → Bool,
        ∃ u v x y : Fin 8,
          graph.Adj u v ∧ graph.Adj x y ∧ s(u, v) ≠ s(x, y) ∧
            c u = c v ∧ c x = c y) ∧
      (∀ deleted : Finset (Sym2 (Fin 8)), deleted.card ≤ 1 →
        ¬(graph.deleteEdges (deleted : Set (Sym2 (Fin 8)))).IsBipartite) :=
  ⟨rfl, graph_has_twelve_edges, graph_cliqueFree_three,
    every_bool_coloring_two_monochromatic_edges, delete_at_most_one_not_bipartite⟩

end Erdos151Eight
