import Mathlib.Data.Fin.VecNotation
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Clique

/-!
# A ten-edge, eight-vertex obstruction to Bool adaptability

The graph and mask 361 are copied as explicit data from the first minimal
graph (`G?Ce^_`) in `topic14/scout-local/classification.json`.  That exploratory
classification is not an assumption of any theorem here.  In particular this
file proves neither completeness of that classification nor a minimum edge
count among all eight-vertex graphs.  It imports no topic12 or scout-local file.

There are four internally disjoint paths from 6 to 7, of lengths 2, 2, 3, 3.
Their edge colours exclude the four possible pairs of colours at 6 and 7.
The formal obstruction below directly eliminates the eight Bool variables.

For each single-edge deletion an explicit near-bipartite vertex colouring has
at most one monochromatic edge.  The elementary global-colour-swap argument
then proves adaptability for every symmetric Bool edge colouring.  Thus every
proper spanning subgraph is adaptable, not just extendable for the fixed mask.

The cone on `Fin 9`, with vertex 8 as hub, is K4-free and has a clique
transversal of size one.  This is a local extension obstruction, not a claimed
counterexample to Erdős 151.

Finite checks use `decide +kernel`.  Compilation is reserved to the central
runner; this source is not itself a record of a successful kernel check.
-/

namespace Erdos151SparseEight

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Edge order used for mask 361, least-significant bit first. -/
def edgeOrder : Fin 10 → Fin 8 × Fin 8 :=
  ![(3, 4), (2, 5), (0, 6), (1, 6), (4, 6),
    (5, 6), (0, 7), (1, 7), (2, 7), (3, 7)]

/-- An explicit unordered edge table; no dependence on an external graph file. -/
def edgeTable : Finset (Sym2 (Fin 8)) :=
  {s(3, 4), s(2, 5), s(0, 6), s(1, 6), s(4, 6),
   s(5, 6), s(0, 7), s(1, 7), s(2, 7), s(3, 7)}

def graph : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet (edgeTable : Set (Sym2 (Fin 8)))

instance : DecidableRel graph.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromEdgeSet (edgeTable : Set (Sym2 (Fin 8)))).Adj)

theorem edgeTable_spec :
    ∀ u v : Fin 8, s(u, v) ∈ edgeTable ↔ graph.Adj u v := by
  decide +kernel

/-- Every table edge has an index in the stated mask order. -/
theorem edgeTable_index :
    ∀ e : Sym2 (Fin 8), e ∈ edgeTable →
      ∃ i : Fin 10, e = s((edgeOrder i).1, (edgeOrder i).2) := by
  decide +kernel

/-- The table describes exactly the actual unordered graph edges. -/
theorem edgeFinset_eq : graph.edgeFinset = edgeTable := by
  ext e
  obtain ⟨u, v⟩ := e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact (edgeTable_spec u v).symm

theorem graph_has_ten_edges : graph.edgeFinset.card = 10 := by
  rw [edgeFinset_eq]
  decide +kernel

private theorem no_triangle :
    ∀ u v w : Fin 8, ¬(graph.Adj u v ∧ graph.Adj u w ∧ graph.Adj v w) := by
  decide +kernel

/-- Triangle-freeness in the standard SimpleGraph predicate. -/
theorem graph_cliqueFree_three : graph.CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact no_triangle u v w ⟨huv, huw, hvw⟩

/-- The five true-coloured unordered edges of mask 361. -/
def trueEdges : Finset (Sym2 (Fin 8)) :=
  {s(3, 4), s(1, 6), s(5, 6), s(0, 7), s(2, 7)}

/-- A total symmetric Bool table, false on all unlisted pairs, including loops. -/
def c (x y : Fin 8) : Bool := decide (s(x, y) ∈ trueEdges)

theorem c_symmetric : ∀ x y : Fin 8, c x y = c y x := by
  decide +kernel

theorem c_mask361 :
    ∀ i : Fin 10, c (edgeOrder i).1 (edgeOrder i).2 = (361 : ℕ).testBit i.val := by
  decide +kernel

/-- The exact local extension condition. -/
def Extends (L : SimpleGraph (Fin 8)) (col : Fin 8 → Fin 8 → Bool)
    (d : Fin 8 → Bool) : Prop :=
  ∀ x y, L.Adj x y → ¬(d x = col x y ∧ d y = col x y)

/-- Adaptability quantifies over every symmetric Bool edge-colour table. -/
def BoolAdaptable (L : SimpleGraph (Fin 8)) : Prop :=
  ∀ col : Fin 8 → Fin 8 → Bool, (∀ x y, col x y = col y x) →
    ∃ d : Fin 8 → Bool, Extends L col d

/-- Ten endpoint conflicts, in precisely `edgeOrder` order. -/
def Conflict (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Prop :=
  (b3 = true  ∧ b4 = true)  ∨ (b2 = false ∧ b5 = false) ∨
  (b0 = false ∧ b6 = false) ∨ (b1 = true  ∧ b6 = true)  ∨
  (b4 = false ∧ b6 = false) ∨ (b5 = true  ∧ b6 = true)  ∨
  (b0 = true  ∧ b7 = true)  ∨ (b1 = false ∧ b7 = false) ∨
  (b2 = true  ∧ b7 = true)  ∨ (b3 = false ∧ b7 = false)

instance (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    Decidable (Conflict b0 b1 b2 b3 b4 b5 b6 b7) := by
  unfold Conflict
  infer_instance

/-- Direct elimination of all eight Bool vertex values, with kernel evaluation
only at the resulting closed leaves. -/
theorem eight_bool_conflict (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    Conflict b0 b1 b2 b3 b4 b5 b6 b7 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide +kernel

/-- Every Bool vertex assignment has an actual graph edge with both endpoints
equal to that edge's prescribed colour. -/
theorem every_vertex_coloring_bad (d : Fin 8 → Bool) :
    ∃ x y : Fin 8, graph.Adj x y ∧ d x = c x y ∧ d y = c x y := by
  have h := eight_bool_conflict (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7)
  unfold Conflict at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact ⟨3, 4, by decide +kernel, h⟩
  · exact ⟨2, 5, by decide +kernel, h⟩
  · exact ⟨0, 6, by decide +kernel, h⟩
  · exact ⟨1, 6, by decide +kernel, h⟩
  · exact ⟨4, 6, by decide +kernel, h⟩
  · exact ⟨5, 6, by decide +kernel, h⟩
  · exact ⟨0, 7, by decide +kernel, h⟩
  · exact ⟨1, 7, by decide +kernel, h⟩
  · exact ⟨2, 7, by decide +kernel, h⟩
  · exact ⟨3, 7, by decide +kernel, h⟩

theorem no_extension : ¬∃ d : Fin 8 → Bool, Extends graph c d := by
  rintro ⟨d, hd⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := every_vertex_coloring_bad d
  exact hd x y hxy ⟨hx, hy⟩

theorem graph_not_boolAdaptable : ¬BoolAdaptable graph := by
  intro h
  exact no_extension (h c c_symmetric)

/-- In particular, a universal triangle-free eight-link extension lemma fails. -/
theorem not_every_triangleFree_eight_adaptable :
    ¬(∀ L : SimpleGraph (Fin 8), L.CliqueFree 3 → BoolAdaptable L) := by
  intro h
  exact graph_not_boolAdaptable (h graph graph_cliqueFree_three)

/-- Delete edge `i` in the explicit ten-edge order. -/
def edgeDeleted (i : Fin 10) : SimpleGraph (Fin 8) :=
  graph.deleteEdges ({s((edgeOrder i).1, (edgeOrder i).2)} : Set (Sym2 (Fin 8)))

instance (i : Fin 10) : DecidableRel (edgeDeleted i).Adj :=
  inferInstanceAs (DecidableRel
    (graph.deleteEdges
      ({s((edgeOrder i).1, (edgeOrder i).2)} : Set (Sym2 (Fin 8)))).Adj)

/-- Vertex masks for direct extensions of the fixed mask after each deletion. -/
def deletionMasks : Fin 10 → ℕ := ![31, 192, 176, 78, 15, 224, 177, 76, 196, 23]

def deletionColor (i : Fin 10) (v : Fin 8) : Bool := (deletionMasks i).testBit v.val

theorem deletionColor_valid :
    ∀ (i : Fin 10) (x y : Fin 8), (edgeDeleted i).Adj x y →
      ¬(deletionColor i x = c x y ∧ deletionColor i y = c x y) := by
  decide +kernel

theorem every_edge_deletion_extends (i : Fin 10) :
    ∃ d : Fin 8 → Bool, Extends (edgeDeleted i) c d :=
  ⟨deletionColor i, deletionColor_valid i⟩

/-- Vertex masks with at most one monochromatic surviving edge. -/
def nearMasks : Fin 10 → ℕ := ![31, 47, 77, 78, 15, 15, 76, 76, 43, 23]

def nearColor (i : Fin 10) (v : Fin 8) : Bool := (nearMasks i).testBit v.val

/-- Index of the only possible monochromatic edge for each near-colouring. -/
def exceptionIndex : Fin 10 → Fin 10 := ![5, 4, 7, 6, 5, 4, 7, 6, 4, 5]

theorem nearColor_spec :
    ∀ (i : Fin 10) (x y : Fin 8), (edgeDeleted i).Adj x y →
      nearColor i x = nearColor i y →
      s(x, y) = s((edgeOrder (exceptionIndex i)).1,
                    (edgeOrder (exceptionIndex i)).2) := by
  decide +kernel

/-- A colouring with at most one monochromatic unordered edge implies
adaptability.  This is the global Bool-swap argument, not a finite search. -/
theorem adaptable_of_nearColor (L : SimpleGraph (Fin 8)) (b : Fin 8 → Bool)
    (hb : ∀ x y u v : Fin 8, L.Adj x y → L.Adj u v →
      b x = b y → b u = b v → s(x, y) = s(u, v)) : BoolAdaptable L := by
  intro col hc
  by_cases hW : ∃ u v : Fin 8, L.Adj u v ∧ b u = b v ∧ b u = col u v
  · obtain ⟨u, v, huv, hcuv, hcu⟩ := hW
    refine ⟨fun z => !b z, ?_⟩
    rintro x y hxy ⟨h1, h2⟩
    have hxy' : b x = b y := Bool.not_inj (h1.trans h2.symm)
    rcases Sym2.eq_iff.mp (hb x y u v hxy huv hxy' hcuv) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hcu] at h1
      exact (Bool.not_eq_self _).mp h1
    · rw [hc, ← hcu, hcuv] at h1
      exact (Bool.not_eq_self _).mp h1
  · refine ⟨b, ?_⟩
    rintro x y hxy ⟨h1, h2⟩
    exact hW ⟨x, y, hxy, h1.trans h2.symm, h1⟩

/-- Strong deletion minimality: every single-edge deletion works for every
symmetric Bool edge colouring, not merely for mask 361. -/
theorem every_edge_deletion_adaptable (i : Fin 10) : BoolAdaptable (edgeDeleted i) := by
  apply adaptable_of_nearColor (edgeDeleted i) (nearColor i)
  intro x y u v hxy huv hxy' huv'
  exact (nearColor_spec i x y hxy hxy').trans (nearColor_spec i u v huv huv').symm

theorem boolAdaptable_mono {H L : SimpleGraph (Fin 8)} (hHL : H ≤ L)
    (hL : BoolAdaptable L) : BoolAdaptable H := by
  intro col hc
  obtain ⟨d, hd⟩ := hL col hc
  exact ⟨d, fun x y hxy => hd x y (hHL hxy)⟩

/-- Every proper spanning subgraph is adaptable.  No catalogue completeness
or global minimum-edge assertion is used. -/
theorem every_proper_subgraph_adaptable (H : SimpleGraph (Fin 8))
    (hH : H < graph) : BoolAdaptable H := by
  classical
  have hle : H ≤ graph := le_of_lt hH
  have hmissing : ∃ u v : Fin 8, graph.Adj u v ∧ ¬H.Adj u v := by
    by_contra hmissing
    apply not_le_of_gt hH
    intro u v huv
    by_contra hnot
    exact hmissing ⟨u, v, huv, hnot⟩
  obtain ⟨u, v, huv, hnot⟩ := hmissing
  obtain ⟨i, hi⟩ := edgeTable_index s(u, v) ((edgeTable_spec u v).mpr huv)
  have hsub : H ≤ edgeDeleted i := by
    intro x y hxy
    change (graph.deleteEdges
      ({s((edgeOrder i).1, (edgeOrder i).2)} : Set (Sym2 (Fin 8)))).Adj x y
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hle hxy, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro heq
    exact hnot ((H.adj_congr_of_sym2 (heq.trans hi.symm)).mp hxy)
  exact boolAdaptable_mono hsub (every_edge_deletion_adaptable i)

theorem edge_minimal_nonadaptable :
    ¬BoolAdaptable graph ∧
      ∀ H : SimpleGraph (Fin 8), H < graph → BoolAdaptable H :=
  ⟨graph_not_boolAdaptable, every_proper_subgraph_adaptable⟩

/-- The sparse link together with its eight hub edges, on vertices 0,...,8. -/
def coneEdgeTable : Finset (Sym2 (Fin 9)) :=
  {s(3, 4), s(2, 5), s(0, 6), s(1, 6), s(4, 6),
   s(5, 6), s(0, 7), s(1, 7), s(2, 7), s(3, 7),
   s(0, 8), s(1, 8), s(2, 8), s(3, 8),
   s(4, 8), s(5, 8), s(6, 8), s(7, 8)}

def cone : SimpleGraph (Fin 9) :=
  SimpleGraph.fromEdgeSet (coneEdgeTable : Set (Sym2 (Fin 9)))

instance : DecidableRel cone.Adj :=
  inferInstanceAs
    (DecidableRel (SimpleGraph.fromEdgeSet (coneEdgeTable : Set (Sym2 (Fin 9)))).Adj)

def linkVertex (v : Fin 8) : Fin 9 := ⟨v.val, lt_trans v.isLt (by decide : 8 < 9)⟩

/-- The induced link on vertices 0,...,7 is exactly the obstruction graph. -/
theorem cone_link :
    ∀ u v : Fin 8, cone.Adj (linkVertex u) (linkVertex v) ↔ graph.Adj u v := by
  decide +kernel

theorem cone_hub_adj : ∀ v : Fin 9, cone.Adj 8 v ↔ v ≠ 8 := by
  decide +kernel

private theorem cone_no_four : ∀ t : Finset (Fin 9), ¬cone.IsNClique 4 t := by
  decide +kernel

theorem cone_cliqueFree_four : cone.CliqueFree 4 := cone_no_four

/-- Every maximal clique contains the universal hub, including singleton
maximal cliques if there were any. -/
theorem cone_hub_mem_of_maximal {s : Finset (Fin 9)}
    (hs : Maximal (fun t : Finset (Fin 9) => cone.IsClique (t : Set (Fin 9))) s) :
    (8 : Fin 9) ∈ s := by
  have hins : cone.IsClique ((insert 8 s : Finset (Fin 9)) : Set (Fin 9)) := by
    rw [Finset.coe_insert]
    apply hs.1.insert
    intro b _ hne
    exact (cone_hub_adj b).mpr hne.symm
  have hsub : insert 8 s ⊆ s := hs.2 hins (Finset.subset_insert 8 s)
  exact hsub (Finset.mem_insert_self 8 s)

theorem cone_hub_transversal : cone.IsCliqueTransversal {(8 : Fin 9)} := by
  intro s hs
  exact ⟨8, cone_hub_mem_of_maximal hs.1, by simp⟩

/-- The cone has a clique transversal of size at most one in the standard
FormalConjecturesForMathlib definition. -/
theorem cone_cliqueTransversalNumber_le_one : cone.cliqueTransversalNumber ≤ 1 := by
  unfold SimpleGraph.cliqueTransversalNumber
  exact csInf_le' ⟨{(8 : Fin 9)}, cone_hub_transversal, by simp⟩

/-- Main local obstruction and its harmless cone, bundled for audit. -/
theorem sparse_obstruction_certificate :
    Fintype.card (Fin 8) = 8 ∧ graph.edgeFinset.card = 10 ∧ graph.CliqueFree 3 ∧
      (∀ x y : Fin 8, c x y = c y x) ∧
      (¬∃ d : Fin 8 → Bool, Extends graph c d) ∧
      (∀ H : SimpleGraph (Fin 8), H < graph → BoolAdaptable H) ∧
      cone.CliqueFree 4 ∧ cone.cliqueTransversalNumber ≤ 1 :=
  ⟨rfl, graph_has_ten_edges, graph_cliqueFree_three, c_symmetric, no_extension,
    every_proper_subgraph_adaptable, cone_cliqueFree_four,
    cone_cliqueTransversalNumber_le_one⟩

end Erdos151SparseEight
